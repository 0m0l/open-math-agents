import OMAReductions.R_oeis_a366274_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction oeis-a366274.R1.H2.R1.H2.R1: even vs odd finite arguments

The parent is the Rosser–Schoenfeld upper bound on `π(x)` over the finite
range `599 ≤ x < 178482302`. That family splits into even `x` (H1) and
odd `x` (H2).
-/

-- Credit: @josephabickel

open Real Nat

namespace OMA.R_oeis_a366274_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, Even x → 599 ≤ x → x < 178482302 →
    (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))

def H2 : Prop :=
  ∀ x : ℕ, Odd x → 599 ≤ x → x < 178482302 →
    (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))

theorem main : H1 → H2 → OMA.R_oeis_a366274_R1_H2_R1.H2 := by
  intro heven hodd x hx599 hx
  rcases Nat.even_or_odd x with h | h
  · exact heven x h hx599 hx
  · exact hodd x h hx599 hx

end OMA.R_oeis_a366274_R1_H2_R1_H2_R1


namespace OMACombCase1


/-! Finite range of the Rosser-Schoenfeld bound pi(x) <= x / log x (1 + 3 / (2 log x)) for 599 <= x < 178482302, checked by a kernel-evaluated wheel-30 sieve (sound and complete, with SWAR
popcounts) and explicit logarithm certificates of the form 2 ^ e <= y ^ 64. -/

namespace OMA.Q1B


/-! Geometric bit patterns -/

/-- bits `0, p, 2p, ..., p (k-1)` -/
def gs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * gs p k

/-- fast closed form of `gs` -/
def gsF (p k : ℕ) : ℕ := (2 ^ (p * k) - 1) / (2 ^ p - 1)

lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [Nat.mul_succ, pow_add, ← ih]
    zify [h1]
    ring

lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k := by
  have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  unfold gsF
  rw [← gs_mul p k, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k) := by
  induction k generalizing i with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hp.ne')]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hp]
      · have : ¬ p ∣ i := fun hd => absurd (Nat.le_of_dvd hi hd) (by omega)
        simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi.ne'), this]
    · rw [ih]
      have hpi : p ≤ i := by omega
      have e : i = (i - p) + p := by omega
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hl⟩
        refine ⟨?_, ?_⟩
        · rw [e]; exact dvd_add hd dvd_rfl
        · rw [Nat.mul_succ]; omega
      · rintro ⟨hd, hl⟩
        refine ⟨(Nat.dvd_sub_iff_left hpi dvd_rfl).mpr hd, ?_⟩
        rw [Nat.mul_succ] at hl; omega

/-! Marks of one sieving prime in a residue class segment -/

/-- first index `i0` with `p ∣ a + 30 * i0`, given `u` with `30 * u = 1 mod p` -/
def i0 (a p u : ℕ) : ℕ := (p - a % p) * u % p

/-- marks the indices `i < S` with `i0 ≤ i` and `p ∣ i - i0` -/
def mk (a S p u : ℕ) : ℕ :=
  if i0 a p u < S then gsF p ((S - 1 - i0 a p u) / p + 1) <<< i0 a p u else 0

lemma testBit_mk {a S p u i : ℕ} (hp : 0 < p) (hi : i < S) :
    (mk a S p u).testBit i = decide (i0 a p u ≤ i ∧ p ∣ i - i0 a p u) := by
  unfold mk
  split_ifs with h
  · rw [Nat.testBit_shiftLeft, gsF_eq hp, testBit_gs hp]
    by_cases h2 : i0 a p u ≤ i
    · have hlt : i - i0 a p u < p * ((S - 1 - i0 a p u) / p + 1) := by
        have := Nat.lt_mul_div_succ (S - 1 - i0 a p u) hp
        omega
      simp [h2, hlt]
    · simp [h2]
  · simp
    omega

/-- the sieve: or of all marks -/
def sv (a S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | q :: qs, acc => sv a S qs (acc ||| mk a S q.1 q.2)

lemma testBit_sv (a S i : ℕ) (L : List (ℕ × ℕ)) (acc : ℕ) :
    (sv a S L acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ q ∈ L, (mk a S q.1 q.2).testBit i = true := by
  induction L generalizing acc with
  | nil => simp [sv]
  | cons q qs ih =>
    simp only [sv, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

/-! Arithmetic of the first index -/

lemma dvd_i0 {a p u : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1) :
    p ∣ a + 30 * i0 a p u := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hu, Nat.cast_one]
  have h2 : ((p - a % p : ℕ) : ZMod p) = - (a : ZMod p) := by
    rw [Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  unfold i0
  push_cast [ZMod.natCast_mod] at h1 ⊢
  rw [h2]
  linear_combination (-(a : ZMod p)) * h1

lemma i0_lt {a p u : ℕ} (hp : 0 < p) : i0 a p u < p := Nat.mod_lt _ hp

lemma marked_of_dvd {a p u i : ℕ} (hp : p.Prime) (hu : 30 * u % p = 1)
    (hd : p ∣ a + 30 * i) : i0 a p u ≤ i ∧ p ∣ i - i0 a p u := by
  have hp0 := hp.pos
  have h0 := dvd_i0 (a := a) hp0 hu
  have hcast : ((i : ℕ) : ZMod p) = ((i0 a p u : ℕ) : ZMod p) := by
    have e1 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have e2 := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hu, Nat.cast_one]
    push_cast at e1 e2 h1
    linear_combination (u : ZMod p) * e1 - (u : ZMod p) * e2 - ((i : ZMod p) - (i0 a p u : ZMod p)) * h1 + ((i : ZMod p) - (i0 a p u : ZMod p))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i0_lt hp0)] at hcast
  rw [← hcast]
  exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod i⟩

lemma dvd_of_marked {a p u i : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1)
    (h : i0 a p u ≤ i ∧ p ∣ i - i0 a p u) : p ∣ a + 30 * i := by
  have h0 := dvd_i0 (a := a) hp hu
  have e : a + 30 * i = (a + 30 * i0 a p u) + 30 * (i - i0 a p u) := by
    have := h.1; zify [this]; ring
  rw [e]
  exact dvd_add h0 (dvd_mul_of_dvd_right h.2 _)

/-! Exactness of the class sieve -/

theorem sieve_iff {a S B : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    {i : ℕ} (hi : i < S) :
    (a + 30 * i).Prime ↔ (sv a S L 0).testBit i = false := by
  constructor
  · intro hpr
    by_contra hm
    rw [Bool.not_eq_false, testBit_sv] at hm
    rcases hm with hm | ⟨q, hq, hm⟩
    · simp at hm
    obtain ⟨hu, h2, hlt⟩ := hL q hq
    rw [testBit_mk (by omega) hi, decide_eq_true_eq] at hm
    have hd := dvd_of_marked (by omega) hu hm
    rcases hpr.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · intro hm
    by_contra hnp
    have hn0 : 0 < a + 30 * i := by omega
    have hq := Nat.minFac_prime (n := a + 30 * i) (by omega)
    have hqd := Nat.minFac_dvd (a + 30 * i)
    have hsq := Nat.minFac_sq_le_self hn0 hnp
    set q := (a + 30 * i).minFac with hqdef
    have hcop : Nat.Coprime (a + 30 * i) 30 := by
      rw [mul_comm]; exact (Nat.coprime_add_mul_right_left a 30 i).mpr ha
    have hq30 : ¬ q ∣ 30 := by
      intro h
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hqd hcop) h
      exact hq.one_lt.ne' this
    have hq7 : 7 ≤ q := by
      by_contra h7
      have h2 := hq.two_le
      interval_cases q <;> (revert hq hq30; decide)
    have hqB : q ≤ B := by
      by_contra hb
      have : (B + 1) * (B + 1) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨u, hu⟩ := hC q hq hq7 hqB
    have hm2 : (sv a S L 0).testBit i = true := by
      rw [testBit_sv]
      refine Or.inr ⟨(q, u), hu, ?_⟩
      rw [testBit_mk hq.pos hi, decide_eq_true_eq]
      exact marked_of_dvd hq (hL _ hu).1 hqd
    rw [hm] at hm2
    exact absurd hm2 (by simp)

/-! SWAR popcount -/

def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + laneSum w n (x / 2 ^ w)

def mskR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * mskR w n

lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n := by
  rw [gsF_eq (by omega)]
  induction n with
  | zero => simp [gs, mskR]
  | succ n ih => simp only [gs, mskR, ← ih]; ring

def stepS (w n x : ℕ) : ℕ :=
  (x &&& (gsF (2 * w) n * (2 ^ w - 1))) + ((x >>> w) &&& (gsF (2 * w) n * (2 ^ w - 1)))

lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n) := by
  have hw1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := w); omega
  have hw2 : x % 2 ^ w < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt x (Nat.two_pow_pos w); omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, mskR, add_comm (2 ^ w - 1), Nat.testBit_two_pow_mul_add _ hw1,
    add_comm (x % 2 ^ w), Nat.testBit_two_pow_mul_add _ hw2]
  split_ifs with h
  · simp [Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction n generalizing x with
  | zero => simp [laneSum]
  | succ n ih =>
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih (x / 2 ^ (2 * w)), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring

def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => popL k (2 * w) (stepS w (2 ^ k) x)

lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x := by
  induction k with
  | zero => intro w _ x; simp [popL]
  | succ k ih =>
    intro w hw x
    simp only [popL]
    rw [show w * 2 ^ (k + 1) = (2 * w) * 2 ^ k by ring, ih (by omega), laneSum_step hw,
      pow_succ, mul_comm]

lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => intro x; simp [laneSum]
  | succ n ih =>
    intro x
    rw [laneSum, ih, Nat.count_succ']
    simp only [pow_one, Nat.testBit_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

/-- popcount of the low `2 ^ d` bits -/
def pcnt (d y : ℕ) : ℕ := popL d 1 y % 2 ^ (2 ^ d)

lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d) := by
  have h := laneSum_popL d (w := 1) one_pos y
  rw [one_mul] at h
  rw [← laneSum_one_count, ← h]
  simp [laneSum, pcnt]

lemma count_mod_two_pow {k n : ℕ} (hk : k ≤ n) (y : ℕ) :
    Nat.count (fun i => (y % 2 ^ k).testBit i = true) n = Nat.count (fun i => y.testBit i = true) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.count_add]
  have h0 : Nat.count (fun j => (y % 2 ^ k).testBit (k + j) = true) m = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp [Nat.testBit_mod_two_pow]
  rw [h0, add_zero]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

/-- primes in the class `a + 30 i`, `i < k` -/
def G (a k : ℕ) : ℕ := Nat.count (fun i => (a + 30 * i).Prime) k

theorem G_eq_pcnt {a S B d k : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    G a k = pcnt d (((2 ^ S - 1) ^^^ sv a S L 0) % 2 ^ k) := by
  rw [pcnt_eq, count_mod_two_pow hkd, G]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [sieve_iff hL hC hB ha h2a (by omega : i < S), Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [(by omega : i < S)]

/-! Residue classes modulo 30 -/

lemma cls30 (P : ℕ → Prop) [DecidablePred P] (b m : ℕ) :
    Nat.count (fun k => P (b + k)) (30 * m) =
      ∑ r ∈ Finset.range 30, Nat.count (fun i => P (b + r + 30 * i)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 30 * (m + 1) = 30 * m + 30 by ring, Nat.count_add, ih,
      Nat.count_eq_card_filter_range (p := fun k => P (b + (30 * m + k))) 30, Finset.card_filter]
    simp only [Nat.count_succ, Finset.sum_add_distrib, Nat.add_left_cancel_iff]
    exact Finset.sum_congr rfl (fun r _ => by rw [show b + (30 * m + r) = b + r + 30 * m by ring])

lemma zc {b d r : ℕ} (hd : 1 < d) (hdb : d ∣ b) (hdr : d ∣ r) (hd30 : d ∣ 30) (hd5 : d ≤ 5) (h30 : 30 ≤ b) (m : ℕ) :
    Nat.count (fun i => (b + r + 30 * i).Prime) m = 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hp
  have hdd : d ∣ b + r + 30 * i := dvd_add (dvd_add hdb hdr) (dvd_mul_of_dvd_left hd30 _)
  rcases hp.eq_one_or_self_of_dvd _ hdd with h | h <;> omega

lemma count_classes (b m : ℕ) (hb : 30 ∣ b) (h : 30 ≤ b) :
    Nat.count Nat.Prime (b + 30 * m) = Nat.count Nat.Prime b +
      (G (b + 1) m + G (b + 7) m + G (b + 11) m + G (b + 13) m + G (b + 17) m +
        G (b + 19) m + G (b + 23) m + G (b + 29) m) := by
  rw [Nat.count_add, cls30]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, G]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 0)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 2)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 3)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 4)]
  rw [zc (d := 5) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 5)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 6)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 8)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 9)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 10)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 12)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 14)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 15)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 16)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 18)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 20)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 21)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 22)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 24)]
  rw [zc (d := 5) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 25)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 26)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 27)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 28)]
  ring

/-- sieve count of one class, prefix `k` -/
def cc (N S d : ℕ) (L : List (ℕ × ℕ)) (k r : ℕ) : ℕ := pcnt d (((2 ^ S - 1) ^^^ sv (N + r) S L 0) % 2 ^ k)

/-- primes in `[N, N + 30 k)` by the sieve -/
def wv (N S d : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  cc N S d L k 1 + cc N S d L k 7 + cc N S d L k 11 + cc N S d L k 13 + cc N S d L k 17 +
    cc N S d L k 19 + cc N S d L k 23 + cc N S d L k 29

theorem win_eq {N S B d k : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N)
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : N + 30 + 30 * S ≤ (B + 1) * (B + 1)) (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    Nat.count Nat.Prime (N + 30 * k) = Nat.count Nat.Prime N + wv N S d L k := by
  rw [count_classes N k hN h30]
  obtain ⟨t, rfl⟩ := hN
  have key : ∀ r, r < 30 → Nat.Coprime r 30 →
      G (30 * t + r) k = cc (30 * t) S d L k r := by
    intro r hr hcop
    apply G_eq_pcnt (B := B) _ hC (by omega) _ (by omega) hkS hkd
    · intro q hq; have := hL q hq; omega
    · rw [show 30 * t + r = r + t * 30 by ring]
      exact (Nat.coprime_add_mul_right_left r 30 t).mpr hcop
  rw [key 1 (by norm_num) (by norm_num), key 7 (by norm_num) (by norm_num),
    key 11 (by norm_num) (by norm_num), key 13 (by norm_num) (by norm_num),
    key 17 (by norm_num) (by norm_num), key 19 (by norm_num) (by norm_num),
    key 23 (by norm_num) (by norm_num), key 29 (by norm_num) (by norm_num)]
  rfl

/-! Trial division -/

def tdAux (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else (n % d != 0) && tdAux n (d + 1) f

def isPrimeTD (n : ℕ) : Bool := decide (2 ≤ n) && tdAux n 2 n

lemma tdAux_true {n d f : ℕ} (h : tdAux n d f = true) {q : ℕ} (hdq : d ≤ q) (hq : q * q ≤ n)
    (hqf : q < d + f) : ¬ q ∣ n := by
  induction f generalizing d with
  | zero => omega
  | succ f ih =>
    simp only [tdAux] at h
    split_ifs at h with h1
    · have : d * d ≤ q * q := Nat.mul_le_mul hdq hdq
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdq with rfl | hlt
      · exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih h.2 hlt (by omega)

lemma tdAux_of_prime {n : ℕ} (hn : n.Prime) : ∀ f d, 2 ≤ d → tdAux n d f = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [tdAux]
    split_ifs with h1
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (by omega)⟩
      intro hm
      have hdv := Nat.dvd_of_mod_eq_zero hm
      rcases hn.eq_one_or_self_of_dvd d hdv with h | h
      · omega
      · subst h; nlinarith

lemma isPrimeTD_iff (n : ℕ) : isPrimeTD n = true ↔ n.Prime := by
  unfold isPrimeTD
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hq := Nat.minFac_prime (n := n) (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hq2 := hq.two_le
    have hqn : n.minFac < 2 + n := by
      have := Nat.minFac_le (n := n) (by omega); omega
    exact tdAux_true h.2 hq2 (by rw [← sq]; exact hsq) hqn (Nat.minFac_dvd n)
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, tdAux_of_prime h n 2 le_rfl⟩

/-! Covering framework -/

def Cov (R : ℕ → Prop) (a b : ℕ) : Prop := ∀ m, a ≤ m → m < b → R m

lemma Cov.refl (R : ℕ → Prop) (a : ℕ) : Cov R a a := fun m h1 h2 => absurd h2 (by omega)

lemma Cov.congr {R : ℕ → Prop} {a b a' b' : ℕ} (h : Cov R a b) (ha : a = a') (hb : b = b') :
    Cov R a' b' := ha ▸ hb ▸ h

lemma Cov.trans {R : ℕ → Prop} {a b c : ℕ} (h1 : Cov R a b) (h2 : Cov R b c) : Cov R a c := by
  intro m ha hc
  by_cases hb : m < b
  · exact h1 m ha hb
  · exact h2 m (by omega) hc

/-- `ok` is sound for `R` with key `κ` -/
def Sound (R : ℕ → Prop) (κ : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ x c x' c', x ≤ x' → Nat.count Nat.Prime x = c → Nat.count Nat.Prime x' = c' →
    ok x c x' c' = true → Cov R (κ x c) (κ x' c')

/-- a runner covering `[x, x + D)` from a base count -/
def RunOK (R : ℕ → Prop) (κ : ℕ → ℕ → ℕ) (D : ℕ) (P : ℕ → Prop) (run : ℕ → ℕ → Bool × ℕ) : Prop :=
  ∀ x c, P x → Nat.count Nat.Prime x = c → (run x c).1 = true →
    Nat.count Nat.Prime (x + D) = (run x c).2 ∧ Cov R (κ x c) (κ (x + D) (run x c).2)

theorem multi {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {D : ℕ} {P : ℕ → Prop} {run : ℕ → ℕ → Bool × ℕ}
    (hr : RunOK R κ D P run) (X0 : ℕ) (Bs : List ℕ) (n : ℕ) (hP : ∀ w < n, P (X0 + D * w))
    (hw : ∀ w < n, (run (X0 + D * w) (Bs.getD w 0)).1 = true ∧
      (run (X0 + D * w) (Bs.getD w 0)).2 = Bs.getD (w + 1) 0)
    (h0 : Nat.count Nat.Prime X0 = Bs.getD 0 0) :
    Nat.count Nat.Prime (X0 + D * n) = Bs.getD n 0 ∧
      Cov R (κ X0 (Bs.getD 0 0)) (κ (X0 + D * n) (Bs.getD n 0)) := by
  induction n with
  | zero => simpa using ⟨h0, Cov.refl R _⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun w hw' => hP w (by omega)) (fun w hw' => hw w (by omega))
    obtain ⟨hw1, hw2⟩ := hw n (by omega)
    obtain ⟨h1, h2⟩ := hr _ _ (hP n (by omega)) ih1 hw1
    rw [hw2, show X0 + D * n + D = X0 + D * (n + 1) by ring] at h1 h2
    exact ⟨h1, ih2.trans h2⟩

/-! Runner 0: trial division, step 1 -/

def run0 (ok : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool → Bool × ℕ
  | _, c, 0, acc => (acc, c)
  | x, c, f + 1, acc =>
    run0 ok (x + 1) (c + if isPrimeTD x then 1 else 0) f
      (acc && ok x c (x + 1) (c + if isPrimeTD x then 1 else 0))

lemma run0_spec {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok) :
    ∀ f x c acc, Nat.count Nat.Prime x = c → (run0 ok x c f acc).1 = true →
      acc = true ∧ Nat.count Nat.Prime (x + f) = (run0 ok x c f acc).2 ∧
        Cov R (κ x c) (κ (x + f) (run0 ok x c f acc).2) := by
  intro f
  induction f with
  | zero => intro x c acc hc h; simp only [run0] at h ⊢; exact ⟨h, by simpa using hc, Cov.refl R _⟩
  | succ f ih =>
    intro x c acc hc h
    simp only [run0] at h ⊢
    have hc' : Nat.count Nat.Prime (x + 1) = c + if isPrimeTD x then 1 else 0 := by
      rw [Nat.count_succ, hc]
      by_cases hp : x.Prime
      · simp [hp, (isPrimeTD_iff x).mpr hp]
      · have : isPrimeTD x = false := by
          rcases h' : isPrimeTD x
          · rfl
          · exact absurd ((isPrimeTD_iff x).mp h') hp
        simp [hp, this]
    obtain ⟨hacc, h1, h2⟩ := ih _ _ _ hc' h
    simp only [Bool.and_eq_true] at hacc
    refine ⟨hacc.1, by rw [← h1]; ring_nf, ?_⟩
    have h3 := hs x c (x + 1) _ (by omega) hc hc' hacc.2
    rw [show x + 1 + f = x + (f + 1) by ring] at h2
    exact h3.trans h2

theorem run0_ok {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    (D : ℕ) : RunOK R κ D (fun _ => True) (fun x c => run0 ok x c D true) := by
  intro x c _ hc h
  obtain ⟨_, h1, h2⟩ := run0_spec hs D x c true hc h
  exact ⟨h1, h2⟩

/-! Runner W: class sieve windows -/

def runW (ok : ℕ → ℕ → ℕ → ℕ → Bool) (N S d g : ℕ) (L : List (ℕ × ℕ)) (base : ℕ) :
    ℕ → ℕ → ℕ → Bool → Bool × ℕ
  | _, c, 0, acc => (acc, c)
  | j, c, f + 1, acc =>
    runW ok N S d g L base (j + 1) (base + wv N S d L (g * (j + 1))) f
      (acc && ok (N + 30 * g * j) c (N + 30 * g * (j + 1)) (base + wv N S d L (g * (j + 1))))

/-- hypotheses on the sieving data -/
def DataOK (N S B : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N) ∧
    (∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L) ∧ N + 30 + 30 * S ≤ (B + 1) * (B + 1)

lemma runW_spec {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    {N S B d g : ℕ} {L : List (ℕ × ℕ)} {base : ℕ} (hN : 30 ∣ N) (h30 : 30 ≤ N)
    (hD : DataOK N S B L) (hSd : S ≤ 2 ^ d) (hbase : Nat.count Nat.Prime N = base) :
    ∀ f j c acc, g * (j + f) ≤ S → Nat.count Nat.Prime (N + 30 * g * j) = c →
      (runW ok N S d g L base j c f acc).1 = true →
      acc = true ∧ Nat.count Nat.Prime (N + 30 * g * (j + f)) = (runW ok N S d g L base j c f acc).2 ∧
        Cov R (κ (N + 30 * g * j) c) (κ (N + 30 * g * (j + f)) (runW ok N S d g L base j c f acc).2) := by
  intro f
  induction f with
  | zero => intro j c acc _ hc h; simp only [runW] at h ⊢; exact ⟨h, by simpa using hc, Cov.refl R _⟩
  | succ f ih =>
    intro j c acc hS hc h
    simp only [runW] at h ⊢
    have hk : g * (j + 1) ≤ S := le_trans (Nat.mul_le_mul_left _ (by omega)) hS
    have hc' : Nat.count Nat.Prime (N + 30 * g * (j + 1)) = base + wv N S d L (g * (j + 1)) := by
      rw [show N + 30 * g * (j + 1) = N + 30 * (g * (j + 1)) by ring, ← hbase]
      exact win_eq hN h30 hD.1 hD.2.1 hD.2.2 hk (hk.trans hSd)
    obtain ⟨hacc, h1, h2⟩ := ih (j + 1) _ _ (by rw [show j + 1 + f = j + (f + 1) by ring]; exact hS) hc' h
    simp only [Bool.and_eq_true] at hacc
    refine ⟨hacc.1, by rw [← h1, show j + 1 + f = j + (f + 1) by ring], ?_⟩
    have h3 := hs _ c _ _ (by nlinarith) hc hc' hacc.2
    rw [show j + 1 + f = j + (f + 1) by ring] at h2
    exact h3.trans h2

theorem runW_ok {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    {S B d g : ℕ} {L : List (ℕ × ℕ)} (hSd : S ≤ 2 ^ d) (hg : g * (S / g) = S) :
    RunOK R κ (30 * S) (fun x => 30 ∣ x ∧ 30 ≤ x ∧ DataOK x S B L)
      (fun x c => runW ok x S d g L c 0 c (S / g) true) := by
  intro x c ⟨hx, h30, hD⟩ hc h
  obtain ⟨_, h1, h2⟩ := runW_spec hs hx h30 hD hSd hc (S / g) 0 c true (by rw [zero_add, hg])
    (by simpa using hc) h
  have e : x + 30 * g * (0 + S / g) = x + 30 * S := by rw [zero_add, mul_assoc, hg]
  rw [e] at h1 h2
  simp only [mul_zero, add_zero] at h2
  exact ⟨h1, h2⟩

lemma compl_of_eq {L : List (ℕ × ℕ)} {B : ℕ}
    (h : L.map Prod.fst = (List.range (B + 1)).filter (fun q => decide (7 ≤ q) && isPrimeTD q)) :
    ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L := by
  intro q hq h7 hB
  have hm : q ∈ L.map Prod.fst := by
    rw [h, List.mem_filter, List.mem_range]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h7, (isPrimeTD_iff q).mpr hq⟩
  obtain ⟨⟨a, u⟩, hmem, hq'⟩ := List.mem_map.mp hm
  simp only at hq'
  subst hq'
  exact ⟨u, hmem⟩

lemma dataOK_of {N0 N S B : ℕ} {L : List (ℕ × ℕ)}
    (h1 : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N0) (hN : N0 ≤ N)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : N + 30 + 30 * S ≤ (B + 1) * (B + 1)) : DataOK N S B L :=
  ⟨fun q hq => by have := h1 q hq; omega, hC, hB⟩


/-! Real-analysis helpers -/

lemma div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) : a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hla : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hlb : 1 ≤ Real.log b := le_trans hla (Real.log_le_log (by linarith) hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a)
    have e : a * (b / a - 1) = b - a := by field_simp
    linarith
  nlinarith

lemma log_ge_log2 {y e q : ℕ} (hy : 0 < y) (h : 2 ^ e ≤ y ^ q) (hq : 0 < q) :
    (e : ℝ) * Real.log 2 / q ≤ Real.log y := by
  have h1 : ((2 : ℝ) ^ e) ≤ (y : ℝ) ^ q := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  rw [div_le_iff₀ (by exact_mod_cast hq)]
  linarith

lemma log_ge_cert {y : ℕ} (hy : 0 < y) :
    (Nat.log2 (y ^ 64) : ℝ) * 0.6931471803 / 64 ≤ Real.log y := by
  have h := log_ge_log2 hy (Nat.log2_self_le (by positivity)) (by norm_num : 0 < 64)
  have h2 := Real.log_two_gt_d9
  have : (Nat.log2 (y ^ 64) : ℝ) * 0.6931471803 ≤ (Nat.log2 (y ^ 64) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  push_cast at h ⊢
  linarith

lemma log_le_cert {y : ℕ} (hy : 0 < y) :
    Real.log y ≤ ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * 0.6931471808 / 64 := by
  have h1 : ((y : ℝ)) ^ 64 ≤ (2 : ℝ) ^ (Nat.log2 (y ^ 64) + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := y ^ 64)).le
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  have : ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h3.le (by positivity)
  push_cast at h2 this ⊢
  linarith

lemma div_log_sq_mono {a b : ℝ} (ha : 9 ≤ a) (hab : a ≤ b) :
    a / Real.log a ^ 2 ≤ b / Real.log b ^ 2 := by
  have hsa : 3 ≤ Real.sqrt a := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ha
  have hm := div_log_mono hsa (Real.sqrt_le_sqrt hab)
  have hla : Real.log (Real.sqrt a) = Real.log a / 2 := Real.log_sqrt (by linarith)
  have hlb : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt (by linarith)
  have hpos : 0 < Real.log (Real.sqrt a) := by
    have := Real.log_le_log (by norm_num) hsa
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) hpos.le) hm 2
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hla, hlb] at hsq
  have e1 : a / (Real.log a / 2) ^ 2 = 4 * (a / Real.log a ^ 2) := by ring
  have e2 : b / (Real.log b / 2) ^ 2 = 4 * (b / Real.log b ^ 2) := by ring
  rw [e1, e2] at hsq
  linarith
/-! The finite hypothesis -/

def Rb (m : ℕ) : Prop := 599 ≤ m → m < 178482302 →
  (Nat.primeCounting m : ℝ) ≤ (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m))

def okB (x _c x' c' : ℕ) : Bool :=
  decide (x' ≤ 599) || (decide (9 ≤ x) &&
    decide (2 * c' * ((Nat.log2 (x ^ 64) + 1) * 6931471808) ^ 2 ≤
      2 * x * ((Nat.log2 (x ^ 64) + 1) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2))

lemma soundB : Sound Rb (fun x _ => x) okB := by
  intro x c x' c' hxx' _ hc' hok m hm1 hm2 h599 hlt
  simp only at hm1 hm2
  simp only [okB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | ⟨h9, hcert⟩
  · omega
  have hpc : (Nat.primeCounting m : ℝ) ≤ (c' : ℝ) := by
    rw [← hc', Nat.primeCounting, Nat.primeCounting', Nat.cast_le]
    exact Nat.count_monotone _ (by omega)
  obtain ⟨e, he⟩ : ∃ e, e = Nat.log2 (x ^ 64) := ⟨_, rfl⟩
  rw [← he] at hcert
  have hU := log_le_cert (y := x) (by omega)
  rw [← he] at hU
  set U := ((e + 1 : ℕ) : ℝ) * 0.6931471808 / 64 with hUdef
  have hx9 : (9 : ℝ) ≤ x := by exact_mod_cast h9
  have hxm : (x : ℝ) ≤ m := by exact_mod_cast (show x ≤ m by omega)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLm : 0 < Real.log m := Real.log_pos (by linarith)
  -- f(m) ≥ f(x)
  have hm1' := div_log_mono (by linarith) hxm
  have hm2' := div_log_sq_mono hx9 hxm
  have hfm : (x : ℝ) / Real.log x + 3 / 2 * ((x : ℝ) / Real.log x ^ 2) ≤
      (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m)) := by
    have : (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m)) =
        (m : ℝ) / Real.log m + 3 / 2 * ((m : ℝ) / Real.log m ^ 2) := by field_simp
    rw [this]; linarith
  -- f(x) ≥ x / U + 1.5 x / U ^ 2 ≥ c'
  have hUpos : 0 < U := lt_of_lt_of_le hLx hU
  have h1 : (x : ℝ) / U ≤ (x : ℝ) / Real.log x := div_le_div_of_nonneg_left (by positivity) hLx hU
  have h2 : (x : ℝ) / U ^ 2 ≤ (x : ℝ) / Real.log x ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hLx.le hU 2)
  have hcR : 2 * (c' : ℝ) * (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2 ≤
      2 * x * (((e + 1 : ℕ) : ℝ) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2 := by
    exact_mod_cast hcert
  have h3 : (c' : ℝ) ≤ (x : ℝ) / U + 3 / 2 * ((x : ℝ) / U ^ 2) := by
    have hU' : U = (((e + 1 : ℕ) : ℝ) * 6931471808) / 640000000000 := by rw [hUdef]; ring
    rw [hU']
    have hp : 0 < (((e + 1 : ℕ) : ℝ) * 6931471808) := by positivity
    rw [div_div_eq_mul_div, div_pow, div_div_eq_mul_div]
    rw [show (x : ℝ) * 640000000000 / (((e + 1 : ℕ) : ℝ) * 6931471808) + 3 / 2 *
        ((x : ℝ) * 640000000000 ^ 2 / (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2) =
        (2 * x * (((e + 1 : ℕ) : ℝ) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2) /
          (2 * (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith


set_option maxRecDepth 100000 in
def L89 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3)]
set_option maxRecDepth 100000 in
def L127 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72)]
set_option maxRecDepth 100000 in
def L1249 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565),(1009,370),(1013,439),(1019,34),(1021,987),(1031,653),(1033,792),(1039,381),(1049,35),(1051,1016),(1061,672),(1063,815),(1069,392),(1087,616),(1091,691),(1093,838),(1097,256),(1103,478),(1109,37),(1117,633),(1123,861),(1129,414),(1151,729),(1153,884),(1163,504),(1171,1132),(1181,748),(1187,277),(1193,517),(1201,1161),(1213,930),(1217,284),(1223,530),(1229,41),(1231,1190),(1237,701),(1249,458)]
set_option maxRecDepth 100000 in
def L13441 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565),(1009,370),(1013,439),(1019,34),(1021,987),(1031,653),(1033,792),(1039,381),(1049,35),(1051,1016),(1061,672),(1063,815),(1069,392),(1087,616),(1091,691),(1093,838),(1097,256),(1103,478),(1109,37),(1117,633),(1123,861),(1129,414),(1151,729),(1153,884),(1163,504),(1171,1132),(1181,748),(1187,277),(1193,517),(1201,1161),(1213,930),(1217,284),(1223,530),(1229,41),(1231,1190),(1237,701),(1249,458),(1259,42),(1277,298),(1279,469),(1283,556),(1289,43),(1291,1248),(1297,735),(1301,824),(1303,999),(1307,305),(1319,44),(1321,1277),(1327,752),(1361,862),(1367,319),(1373,595),(1381,1335),(1399,513),(1409,47),(1423,1091),(1427,333),(1429,524),(1433,621),(1439,48),(1447,820),(1451,919),(1453,1114),(1459,535),(1471,1422),(1481,938),(1483,1137),(1487,347),(1489,546),(1493,647),(1499,50),(1511,957),(1523,660),(1531,1480),(1543,1183),(1549,568),(1553,673),(1559,52),(1567,888),(1571,995),(1579,579),(1583,686),(1597,905),(1601,1014),(1607,375),(1609,590),(1613,699),(1619,54),(1621,1567),(1627,922),(1637,382),(1657,939),(1663,1275),(1667,389),(1669,612),(1693,1298),(1697,396),(1699,623),(1709,57),(1721,1090),(1723,1321),(1733,751),(1741,1683),(1747,990),(1753,1344),(1759,645),(1777,1007),(1783,1367),(1787,417),(1789,656),(1801,1741),(1811,1147),(1823,790),(1831,1770),(1847,431),(1861,1799),(1867,1058),(1871,1185),(1873,1436),(1877,438),(1879,689),(1889,63),(1901,1204),(1907,445),(1913,829),(1931,1223),(1933,1482),(1949,65),(1951,1886),(1973,855),(1979,66),(1987,1126),(1993,1528),(1997,466),(1999,733),(2003,868),(2011,1944),(2017,1143),(2027,473),(2029,744),(2039,68),(2053,1574),(2063,894),(2069,69),(2081,1318),(2083,1597),(2087,487),(2089,766),(2099,70),(2111,1337),(2113,1620),(2129,71),(2131,2060),(2137,1211),(2141,1356),(2143,1643),(2153,933),(2161,2089),(2179,799),(2203,1689),(2207,515),(2213,959),(2221,2147),(2237,522),(2239,821),(2243,972),(2251,2176),(2267,529),(2269,832),(2273,985),(2281,2205),(2287,1296),(2293,1758),(2297,536),(2309,77),(2311,2234),(2333,1011),(2339,78),(2341,2263),(2347,1330),(2351,1489),(2357,550),(2371,2292),(2377,1347),(2381,1508),(2383,1827),(2389,876),(2393,1037),(2399,80),(2411,1527),(2417,564),(2423,1050),(2437,1381),(2441,1546),(2447,571),(2459,82),(2467,1398),(2473,1896),(2477,578),(2503,1919),(2521,2437),(2531,1603),(2539,931),(2543,1102),(2549,85),(2551,2466),(2557,1449),(2579,86),(2591,1641),(2593,1988),(2609,87),(2617,1483),(2621,1660),(2633,1141),(2647,1500),(2657,620),(2659,975),(2663,1154),(2671,2582),(2677,1517),(2683,2057),(2687,627),(2689,986),(2693,1167),(2699,90),(2707,1534),(2711,1717),(2713,2080),(2719,997),(2729,91),(2731,2640),(2741,1736),(2749,1008),(2753,1193),(2767,1568),(2777,648),(2789,93),(2791,2698),(2797,1585),(2801,1774),(2803,2149),(2819,94),(2833,2172),(2837,662),(2843,1232),(2851,2756),(2857,1619),(2861,1812),(2879,96),(2887,1636),(2897,676),(2903,1258),(2909,97),(2917,1653),(2927,683),(2939,98),(2953,2264),(2957,690),(2963,1284),(2969,99),(2971,2872),(2999,100),(3001,2901),(3011,1907),(3019,1107),(3023,1310),(3037,1721),(3041,1926),(3049,1118),(3061,2959),(3067,1738),(3079,1129),(3083,1336),(3089,103),(3109,1140),(3119,104),(3121,3017),(3137,732),(3163,2425),(3167,739),(3169,1162),(3181,3075),(3187,1806),(3191,2021),(3203,1388),(3209,107),(3217,1823),(3221,2040),(3229,1184),(3251,2059),(3253,2494),(3257,760),(3259,1195),(3271,3162),(3299,110),(3301,3191),(3307,1874),(3313,2540),(3319,1217),(3323,1440),(3329,111),(3331,3220),(3343,2563),(3347,781),(3359,112),(3361,3249),(3371,2135),(3373,2586),(3389,113),(3391,3278),(3407,795),(3413,1479),(3433,2632),(3449,115),(3457,1959),(3461,2192),(3463,2655),(3467,809),(3469,1272),(3491,2211),(3499,1283),(3511,3394),(3517,1993),(3527,823),(3529,1294),(3533,1531),(3539,118),(3541,3423),(3547,2010),(3557,830),(3559,1305),(3571,3452),(3581,2268),(3583,2747),(3593,1557),(3607,2044),(3613,2770),(3617,844),(3623,1570),(3631,3510),(3637,2061),(3643,2793),(3659,122),(3671,2325),(3673,2816),(3677,858),(3691,3568),(3697,2095),(3701,2344),(3709,1360),(3719,124),(3727,2112),(3733,2862),(3739,1371),(3761,2382),(3767,879),(3769,1382),(3779,126),(3793,2908),(3797,886),(3803,1648),(3821,2420),(3823,2931),(3833,1661),(3847,2180),(3851,2439),(3853,2954),(3863,1674),(3877,2197),(3881,2458),(3889,1426),(3907,2214),(3911,2477),(3917,914),(3919,1437),(3923,1700),(3929,131),(3931,3800),(3943,3023),(3947,921),(3967,2248),(3989,133),(4001,2534),(4003,3069),(4007,935),(4013,1739),(4019,134),(4021,3887),(4027,2282),(4049,135),(4051,3916),(4057,2299),(4073,1765),(4079,136),(4091,2591),(4093,3138),(4099,1503),(4111,3974),(4127,963),(4129,1514),(4133,1791),(4139,138),(4153,3184),(4157,970),(4159,1525),(4177,2367),(4201,4061),(4211,2667),(4217,984),(4219,1547),(4229,141),(4231,4090),(4241,2686),(4243,3253),(4253,1843),(4259,142),(4261,4119),(4271,2705),(4273,3276),(4283,1856),(4289,143),(4297,2435),(4327,2452),(4337,1012),(4339,1591),(4349,145),(4357,2469),(4363,3345),(4373,1895),(4391,2781),(4397,1026),(4409,147),(4421,2800),(4423,3391),(4441,4293),(4447,2520),(4451,2819),(4457,1040),(4463,1934),(4481,2838),(4483,3437),(4493,1947),(4507,2554),(4513,3460),(4517,1054),(4519,1657),(4523,1960),(4547,1061),(4549,1668),(4561,4409),(4567,2588),(4583,1986),(4591,4438),(4597,2605),(4603,3529),(4621,4467),(4637,1082),(4639,1701),(4643,2012),(4649,155),(4651,4496),(4657,2639),(4663,3575),(4673,2025),(4679,156),(4691,2971),(4703,2038),(4721,2990),(4723,3621),(4729,1734),(4733,2051),(4751,3009),(4759,1745),(4783,3667),(4787,1117),(4789,1756),(4793,2077),(4799,160),(4801,4641),(4813,3690),(4817,1124),(4831,4670),(4861,4699),(4871,3085),(4877,1138),(4889,163),(4903,3759),(4909,1800),(4919,164),(4931,3123),(4933,3782),(4937,1152),(4943,2142),(4951,4786),(4957,2809),(4967,1159),(4969,1822),(4973,2155),(4987,2826),(4993,3828),(4999,1833),(5003,2168),(5009,167),(5011,4844),(5021,3180),(5023,3851),(5039,168),(5051,3199),(5059,1855),(5077,2877),(5081,3218),(5087,1187),(5099,170),(5101,4931),(5107,2894),(5113,3920),(5119,1877),(5147,1201),(5153,2233),(5167,2928),(5171,3275),(5179,1899),(5189,173),(5197,2945),(5209,1910),(5227,2962),(5231,3313),(5233,4012),(5237,1222),(5261,3332),(5273,2285),(5279,176),(5281,5105),(5297,1236),(5303,2298),(5309,177),(5323,4081),(5333,2311),(5347,3030),(5351,3389),(5381,3408),(5387,1257),(5393,2337),(5399,180),(5407,3064),(5413,4150),(5417,1264),(5419,1987),(5431,5250),(5437,3081),(5441,3446),(5443,4173),(5449,1998),(5471,3465),(5477,1278),(5479,2009),(5483,2376),(5501,3484),(5503,4219),(5507,1285),(5519,184),(5521,5337),(5527,3132),(5531,3503),(5557,3149),(5563,4265),(5569,2042),(5573,2415),(5581,5395),(5591,3541),(5623,4311),(5639,188),(5641,5453),(5647,3200),(5651,3579),(5653,4334),(5657,1320),(5659,2075),(5669,189),(5683,4357),(5689,2086),(5693,2467),(5701,5511),(5711,3617),(5717,1334),(5737,3251),(5741,3636),(5743,4403),(5749,2108),(5779,2119),(5783,2506),(5791,5598),(5801,3674),(5807,1355),(5813,2519),(5821,5627),(5827,3302),(5839,2141),(5843,2532),(5849,195),(5851,5656),(5857,3319),(5861,3712),(5867,1369),(5869,2152),(5879,196),(5881,5685),(5897,1376),(5903,2558),(5923,4541),(5927,1383),(5939,198),(5953,4564),(5981,3788),(5987,1397),(6007,3404),(6011,3807),(6029,201),(6037,3421),(6043,4633),(6047,1411),(6053,2623),(6067,3438),(6073,4656),(6079,2229),(6089,203),(6091,5888),(6101,3864),(6113,2649),(6121,5917),(6131,3883),(6133,4702),(6143,2662),(6151,5946),(6163,4725),(6173,2675),(6197,1446),(6199,2273),(6203,2688),(6211,6004),(6217,3523),(6221,3940),(6229,2284),(6247,3540),(6257,1460),(6263,2714),(6269,209),(6271,6062),(6277,3557),(6287,1467),(6299,210),(6301,6091),(6311,3997),(6317,1474),(6323,2740),(6329,211),(6337,3591),(6343,4863),(6353,2753),(6359,212),(6361,6149),(6367,3608),(6373,4886),(6379,2339),(6389,213),(6397,3625),(6421,6207),(6427,3642),(6449,215),(6451,6236),(6469,2372),(6473,2805),(6481,6265),(6491,4111),(6521,4130),(6529,2394),(6547,3710),(6551,4149),(6553,5024),(6563,2844),(6569,219),(6571,6352),(6577,3727),(6581,4168),(6599,220),(6607,3744),(6619,2427),(6637,3761),(6653,2883),(6659,222),(6661,6439),(6673,5116),(6679,2449),(6689,223),(6691,6468),(6701,4244),(6703,5139),(6709,2460),(6719,224),(6733,5162),(6737,1572),(6761,4282),(6763,5185),(6779,226),(6781,6555),(6791,4301),(6793,5208),(6803,2948),(6823,5231),(6827,1593),(6829,2504),(6833,2961),(6841,6613),(6857,1600),(6863,2974),(6869,229),(6871,6642),(6883,5277),(6899,230),(6907,3914),(6911,4377),(6917,1614),(6947,1621),(6949,2548),(6959,232),(6961,6729),(6967,3948),(6971,4415),(6977,1628),(6983,3026),(6991,6758),(6997,3965),(7001,4434),(7013,3039),(7019,234),(7027,3982),(7039,2581),(7043,3052),(7057,3999),(7069,2592),(7079,236),(7103,3078),(7109,237),(7121,4510),(7127,1663),(7129,2614),(7151,4529),(7159,2625),(7177,4067),(7187,1677),(7193,3117),(7207,4084),(7211,4567),(7213,5530),(7219,2647),(7229,241),(7237,4101),(7243,5553),(7247,1691),(7253,3143),(7283,3156),(7297,4135),(7307,1705),(7309,2680),(7321,7077),(7331,4643),(7333,5622),(7349,245),(7351,7106),(7369,2702),(7393,5668),(7411,7164),(7417,4203),(7433,3221),(7451,4719),(7457,1740),(7459,2735),(7477,4237),(7481,4738),(7487,1747),(7489,2746),(7499,250),(7507,4254),(7517,1754),(7523,3260),(7529,251),(7537,4271),(7541,4776),(7547,1761),(7549,2768),(7559,252),(7561,7309),(7573,5806),(7577,1768),(7583,3286),(7589,253),(7591,7338),(7603,5829),(7607,1775),(7621,7367),(7639,2801),(7643,3312),(7649,255),(7669,2812),(7673,3325),(7681,7425),(7687,4356),(7691,4871),(7699,2823),(7703,3338),(7717,4373),(7723,5921),(7727,1803),(7741,7483),(7753,5944),(7757,1810),(7759,2845),(7789,2856),(7793,3377),(7817,1824),(7823,3390),(7829,261),(7841,4966),(7853,3403),(7867,4458),(7873,6036),(7877,1838),(7879,2889),(7883,3416),(7901,5004),(7907,1845),(7919,264),(7927,4492),(7933,6082),(7937,1852),(7949,265),(7951,7686),(7963,6105),(7993,6128),(8009,267),(8011,7744),(8017,4543),(8039,268),(8053,6174),(8059,2955),(8069,269),(8081,5118),(8087,1887),(8089,2966),(8093,3507),(8101,7831),(8111,5137),(8117,1894),(8123,3520),(8147,1901),(8161,7889),(8167,4628),(8171,5175),(8179,2999),(8191,7918),(8209,3010),(8219,274),(8221,7947),(8231,5213),(8233,6312),(8237,1922),(8243,3572),(8263,6335),(8269,3032),(8273,3585),(8287,4696),(8291,5251),(8293,6358),(8297,1936),(8311,8034),(8317,4713),(8329,3054),(8353,6404),(8363,3624),(8369,279),(8377,4747),(8387,1957),(8389,3076),(8419,3087),(8423,3650),(8429,281),(8431,8150),(8443,6473),(8447,1971),(8461,8179),(8467,4798),(8501,5384),(8513,3689),(8521,8237),(8527,4832),(8537,1992),(8539,3131),(8543,3702),(8563,6565),(8573,3715),(8581,8295),(8597,2006),(8599,3153),(8609,287),(8623,6611),(8627,2013),(8629,3164),(8641,8353),(8647,4900),(8663,3754),(8669,289),(8677,4917),(8681,5498),(8689,3186),(8693,3767),(8699,290),(8707,4934),(8713,6680),(8719,3197),(8731,8440),(8737,4951),(8741,5536),(8747,2041),(8753,3793),(8761,8469),(8779,3219),(8783,3806),(8803,6749),(8807,2055),(8819,294),(8821,8527),(8831,5593),(8837,2062),(8839,3241),(8849,295),(8861,5612),(8863,6795),(8867,2069),(8887,5036),(8893,6818),(8923,6841),(8929,3274),(8933,3871),(8941,8643),(8951,5669),(8963,3884),(8969,299),(8971,8672),(8999,300),(9001,8701),(9007,5104),(9011,5707),(9013,6910),(9029,301),(9041,5726),(9043,6933),(9049,3318),(9059,302),(9067,5138),(9091,8788),(9103,6979),(9109,3340),(9127,5172),(9133,7002),(9137,2132),(9151,8846),(9157,5189),(9161,5802),(9173,3975),(9181,8875),(9187,5206),(9199,3373),(9203,3988),(9209,307),(9221,5840),(9227,2153),(9239,308),(9241,8933),(9257,2160),(9277,5257),(9281,5878),(9283,7117),(9293,4027),(9311,5897),(9319,3417),(9323,4040),(9337,5291),(9341,5916),(9343,7163),(9349,3428),(9371,5935),(9377,2188),(9391,9078),(9397,5325),(9403,7209),(9413,4079),(9419,314),(9421,9107),(9431,5973),(9433,7232),(9437,2202),(9439,3461),(9461,5992),(9463,7255),(9467,2209),(9473,4105),(9479,316),(9491,6011),(9497,2216),(9511,9194),(9521,6030),(9533,4131),(9539,318),(9547,5410),(9551,6049),(9587,2237),(9601,9281),(9613,7370),(9619,3527),(9623,4170),(9629,321),(9631,9310),(9643,7393),(9649,3538),(9661,9339),(9677,2258),(9679,3549),(9689,323),(9697,5495),(9719,324),(9721,9397),(9733,7462),(9739,3571),(9743,4222),(9749,325),(9767,2279),(9769,3582),(9781,9455),(9787,5546),(9791,6201),(9803,4248),(9811,9484),(9817,5563),(9829,3604),(9833,4261),(9839,328),(9851,6239),(9857,2300),(9859,3615),(9871,9542),(9883,7577),(9887,2307),(9901,9571),(9907,5614),(9923,4300),(9929,331),(9931,9600),(9941,6296),(9949,3648),(9967,5648),(9973,7646),(10007,2335),(10009,3670),(10037,2342),(10039,3681),(10061,6372),(10067,2349),(10069,3692),(10079,336),(10091,6391),(10093,7738),(10099,3703),(10103,4378),(10111,9774),(10133,4391),(10139,338),(10141,9803),(10151,6429),(10159,3725),(10163,4404),(10169,339),(10177,5767),(10181,6448),(10193,4417),(10211,6467),(10223,4430),(10243,7853),(10247,2391),(10253,4443),(10259,342),(10267,5818),(10271,6505),(10273,7876),(10289,343),(10301,6524),(10303,7899),(10313,4469),(10321,9977),(10331,6543),(10333,7922),(10337,2412),(10343,4482),(10357,5869),(10369,3802),(10391,6581),(10399,3813),(10427,2433),(10429,3824),(10433,4521),(10453,8014),(10457,2440),(10459,3835),(10463,4534),(10477,5937),(10487,2447),(10499,350),(10501,10151),(10513,8060),(10529,351),(10531,10180),(10559,352),(10567,5988),(10589,353),(10597,6005),(10601,6714),(10607,2475),(10613,4599),(10627,6022),(10631,6733),(10639,3901),(10651,10296),(10657,6039),(10663,8175),(10667,2489),(10687,6056),(10691,6771),(10709,357),(10711,10354),(10723,8221),(10729,3934),(10733,4651),(10739,358),(10753,8244),(10771,10412),(10781,6828),(10789,3956),(10799,360),(10831,10470),(10837,6141),(10847,2531),(10853,4703),(10859,362),(10861,10499),(10867,6158),(10883,4716),(10889,363),(10891,10528),(10903,8359),(10909,4000),(10937,2552),(10939,4011),(10949,365),(10957,6209),(10973,4755),(10979,366),(10987,6226),(10993,8428),(11003,4768),(11027,2573),(11047,6260),(11057,2580),(11059,4055),(11069,369),(11071,10702),(11083,8497),(11087,2587),(11093,4807),(11113,8520),(11117,2594),(11119,4077),(11131,10760),(11149,4088),(11159,372),(11161,10789),(11171,7075),(11173,8566),(11177,2608),(11197,6345),(11213,4859),(11239,4121),(11243,4872),(11251,10876),(11257,6379),(11261,7132),(11273,4885),(11279,376),(11287,6396),(11299,4143),(11311,10934),(11317,6413),(11321,7170),(11329,4154),(11351,7189),(11353,8704),(11369,379),(11383,8727),(11393,4937),(11399,380),(11411,7227),(11423,4950),(11437,6481),(11443,8773),(11447,2671),(11467,6498),(11471,7265),(11483,4976),(11489,383),(11491,11108),(11497,6515),(11503,8819),(11519,384),(11527,6532),(11549,385),(11551,11166),(11579,386),(11587,6566),(11593,8888),(11597,2706),(11617,6583),(11621,7360),(11633,5041),(11657,2720),(11677,6617),(11681,7398),(11689,4286),(11699,390),(11701,11311),(11717,2734),(11719,4297),(11731,11340),(11743,9003),(11777,2748),(11779,4319),(11783,5106),(11789,393),(11801,7474),(11807,2755),(11813,5119),(11821,11427),(11827,6702),(11831,7493),(11833,9072),(11839,4341),(11863,9095),(11867,2769),(11887,6736),(11897,2776),(11903,5158),(11909,397),(11923,9141),(11927,2783),(11933,5171),(11939,398),(11941,11543),(11953,9164),(11959,4385),(11969,399),(11971,11572),(11981,7588),(11987,2797),(12007,6804),(12011,7607),(12037,6821),(12041,7626),(12043,9233),(12049,4418),(12071,7645),(12073,9256),(12097,6855),(12101,7664),(12107,2825),(12109,4440),(12113,5249),(12119,404),(12143,5262),(12149,405),(12157,6889),(12161,7702),(12163,9325),(12197,2846),(12203,5288),(12211,11804),(12227,2853),(12239,408),(12241,11833),(12251,7759),(12253,9394),(12263,5314),(12269,409),(12277,6957),(12281,7778),(12289,4506),(12301,11891),(12323,5340),(12329,411),(12343,9463),(12347,2881),(12373,9486),(12377,2888),(12379,4539),(12391,11978),(12401,7854),(12409,4550),(12413,5379),(12421,12007),(12433,9532),(12437,2902),(12451,12036),(12457,7059),(12473,5405),(12479,416),(12487,7076),(12491,7911),(12497,2916),(12503,5418),(12511,12094),(12517,7093),(12527,2923),(12539,418),(12541,12123),(12547,7110),(12553,9624),(12569,419),(12577,7127),(12583,9647),(12589,4616),(12601,12181),(12611,7987),(12613,9670),(12619,4627),(12637,7161),(12641,8006),(12647,2951),(12653,5483),(12659,422),(12671,8025),(12689,423),(12697,7195),(12703,9739),(12713,5509),(12721,12297),(12739,4671),(12743,5522),(12757,7229),(12763,9785),(12781,12355),(12791,8101),(12799,4693),(12809,427),(12821,8120),(12823,9831),(12829,4704),(12841,12413),(12853,9854),(12889,4726),(12893,5587),(12899,430),(12907,7314),(12911,8177),(12917,3014),(12919,4737),(12923,5600),(12941,8196),(12953,5613),(12959,432),(12967,7348),(12973,9946),(12979,4759),(12983,5626),(13001,8234),(13003,9969),(13007,3035),(13009,4770),(13033,9992),(13037,3042),(13043,5652),(13049,435),(13063,10015),(13093,10038),(13099,4803),(13103,5678),(13109,437),(13121,8310),(13127,3063),(13147,7450),(13151,8329),(13159,4825),(13163,5704),(13171,12732),(13177,7467),(13183,10107),(13187,3077),(13217,3084),(13219,4847),(13229,441),(13241,8386),(13249,4858),(13259,442),(13267,7518),(13291,12848),(13297,7535),(13309,4880),(13313,5769),(13327,7552),(13331,8443),(13337,3112),(13339,4891),(13367,3119),(13381,12935),(13397,3126),(13399,4913),(13411,12964),(13417,7603),(13421,8500),(13441,12993)]
def Bs0 : List ℕ := [0, 5, 9, 11, 15, 17, 20, 23, 24, 28, 30]
def Bs1 : List ℕ := [30, 929]
def Bs2 : List ℕ := [929, 1695]
def Bs3 : List ℕ := [1695, 3230, 4689, 6104, 7474, 8826, 10158, 11473, 12785, 14082, 15342, 16615, 17885, 19141, 20389, 21623, 22855, 24086, 25302, 26511, 27741, 28958, 30164, 31364, 32532, 33738, 34900, 36084, 37310, 38453, 39636, 40816, 41993, 43161, 44328, 45483, 46622, 47797, 48962, 50123, 51256, 52381, 53530, 54681, 55832, 56972, 58109, 59262, 60369, 61520, 62656, 63797, 64917, 66056, 67177, 68288, 69417, 70554, 71662, 72782, 73908, 75016, 76119, 77220, 78321, 79462, 80576, 81662, 82758, 83852, 84958, 86083, 87193, 88303, 89387, 90513, 91630, 92734, 93804, 94897, 95966, 97081, 98196, 99286, 100361, 101437, 102523, 103606, 104690, 105802, 106879, 107965, 109037, 110132, 111221, 112301, 113380, 114472, 115573, 116613]
def Bs4 : List ℕ := [116613, 250214, 378700, 504077, 627366, 749022, 869402, 988715, 1107094, 1224705, 1341551, 1457802, 1573496, 1688609]
def Bs5 : List ℕ := [1688609, 1803154, 1917526, 2031235, 2144402, 2257261, 2370175, 2482648, 2594550, 2706231, 2817784, 2928793, 3039851, 3150554, 3260883, 3371104, 3481197, 3591006, 3700586, 3810105, 3919350, 4028441, 4137334, 4246175, 4354604, 4463108, 4571246, 4679153, 4787410, 4895092, 5002691, 5110177, 5217428, 5324859, 5431929, 5539112, 5646076, 5752673, 5859359, 5966033, 6072556, 6179006, 6285420, 6391367, 6497490, 6603185, 6709096, 6814693, 6920384, 7025904, 7131534, 7236925, 7342363, 7447544, 7552535, 7657693, 7762551, 7867347, 7972037, 8077064, 8181714, 8286414, 8390904, 8495137, 8599333, 8703686, 8808007, 8911925, 9016192, 9120086, 9224207, 9327998, 9431873, 9535729, 9639501, 9743138, 9846729, 9950346, 10053898]

set_option maxHeartbeats 100000000 in
theorem main : ∀ x : ℕ, 599 ≤ x → x < 178482302 → (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x)) := by
  have p0 := multi (run0_ok soundB 12) 0 Bs0 10 (fun _ _ => trivial)
    (by intro w hw; interval_cases w <;> decide +kernel) (by decide +kernel)
  have c0 : Cov Rb 0 120 := Cov.congr p0.2 (by decide +kernel) (by decide +kernel)
  have hL11 : ∀ q ∈ L89, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 120 := by decide +kernel
  have hL12 := compl_of_eq (L := L89) (B := 89) (by decide +kernel)
  have hw1 : ∀ w < 1, (runW okB (120 + 30 * 239 * w) 239 8 1 L89 (Bs1.getD w 0) 0 (Bs1.getD w 0)
      (239 / 1) true).1 = true ∧ (runW okB (120 + 30 * 239 * w) 239 8 1 L89 (Bs1.getD w 0) 0
      (Bs1.getD w 0) (239 / 1) true).2 = Bs1.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h01 : Nat.count Nat.Prime 120 = Bs1.getD 0 0 := by
    rw [show (120 : ℕ) = 0 + 12 * 10 by norm_num, p0.1]; decide +kernel
  have p1 := multi (runW_ok soundB (S := 239) (B := 89) (d := 8) (g := 1) (L := L89)
      (by norm_num) (by norm_num)) 120 Bs1 1
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL11 (by omega) hL12 (by omega)⟩)
    hw1 h01
  have c1 : Cov Rb 120 7290 := Cov.congr p1.2 (by decide +kernel) (by decide +kernel)
  have hL21 : ∀ q ∈ L127, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 7290 := by decide +kernel
  have hL22 := compl_of_eq (L := L127) (B := 127) (by decide +kernel)
  have hw2 : ∀ w < 1, (runW okB (7290 + 30 * 239 * w) 239 8 1 L127 (Bs2.getD w 0) 0 (Bs2.getD w 0)
      (239 / 1) true).1 = true ∧ (runW okB (7290 + 30 * 239 * w) 239 8 1 L127 (Bs2.getD w 0) 0
      (Bs2.getD w 0) (239 / 1) true).2 = Bs2.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h02 : Nat.count Nat.Prime 7290 = Bs2.getD 0 0 := by
    rw [show (7290 : ℕ) = 120 + 30 * 239 * 1 by norm_num, p1.1]; decide +kernel
  have p2 := multi (runW_ok soundB (S := 239) (B := 127) (d := 8) (g := 1) (L := L127)
      (by norm_num) (by norm_num)) 7290 Bs2 1
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL21 (by omega) hL22 (by omega)⟩)
    hw2 h02
  have c2 : Cov Rb 7290 14460 := Cov.congr p2.2 (by decide +kernel) (by decide +kernel)
  have hL31 : ∀ q ∈ L1249, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 14460 := by decide +kernel
  have hL32 := compl_of_eq (L := L1249) (B := 1249) (by decide +kernel)
  have hw3 : ∀ w < 99, (runW okB (14460 + 30 * 512 * w) 512 9 8 L1249 (Bs3.getD w 0) 0 (Bs3.getD w 0)
      (512 / 8) true).1 = true ∧ (runW okB (14460 + 30 * 512 * w) 512 9 8 L1249 (Bs3.getD w 0) 0
      (Bs3.getD w 0) (512 / 8) true).2 = Bs3.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h03 : Nat.count Nat.Prime 14460 = Bs3.getD 0 0 := by
    rw [show (14460 : ℕ) = 7290 + 30 * 239 * 1 by norm_num, p2.1]; decide +kernel
  have p3 := multi (runW_ok soundB (S := 512) (B := 1249) (d := 9) (g := 8) (L := L1249)
      (by norm_num) (by norm_num)) 14460 Bs3 99
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL31 (by omega) hL32 (by omega)⟩)
    hw3 h03
  have c3 : Cov Rb 14460 1535100 := Cov.congr p3.2 (by decide +kernel) (by decide +kernel)
  have hL41 : ∀ q ∈ L13441, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 1535100 := by decide +kernel
  have hL42 := compl_of_eq (L := L13441) (B := 13441) (by decide +kernel)
  have hw4 : ∀ w < 13, (runW okB (1535100 + 30 * 65536 * w) 65536 16 1024 L13441 (Bs4.getD w 0) 0 (Bs4.getD w 0)
      (65536 / 1024) true).1 = true ∧ (runW okB (1535100 + 30 * 65536 * w) 65536 16 1024 L13441 (Bs4.getD w 0) 0
      (Bs4.getD w 0) (65536 / 1024) true).2 = Bs4.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h04 : Nat.count Nat.Prime 1535100 = Bs4.getD 0 0 := by
    rw [show (1535100 : ℕ) = 14460 + 30 * 512 * 99 by norm_num, p3.1]; decide +kernel
  have p4 := multi (runW_ok soundB (S := 65536) (B := 13441) (d := 16) (g := 1024) (L := L13441)
      (by norm_num) (by norm_num)) 1535100 Bs4 13
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL41 (by omega) hL42 (by omega)⟩)
    hw4 h04
  have c4 : Cov Rb 1535100 27094140 := Cov.congr p4.2 (by decide +kernel) (by decide +kernel)
  have hL51 : ∀ q ∈ L13441, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 27094140 := by decide +kernel
  have hL52 := compl_of_eq (L := L13441) (B := 13441) (by decide +kernel)
  have hw5 : ∀ w < 78, (runW okB (27094140 + 30 * 65536 * w) 65536 16 16384 L13441 (Bs5.getD w 0) 0 (Bs5.getD w 0)
      (65536 / 16384) true).1 = true ∧ (runW okB (27094140 + 30 * 65536 * w) 65536 16 16384 L13441 (Bs5.getD w 0) 0
      (Bs5.getD w 0) (65536 / 16384) true).2 = Bs5.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h05 : Nat.count Nat.Prime 27094140 = Bs5.getD 0 0 := by
    rw [show (27094140 : ℕ) = 1535100 + 30 * 65536 * 13 by norm_num, p4.1]; decide +kernel
  have p5 := multi (runW_ok soundB (S := 65536) (B := 13441) (d := 16) (g := 16384) (L := L13441)
      (by norm_num) (by norm_num)) 27094140 Bs5 78
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL51 (by omega) hL52 (by omega)⟩)
    hw5 h05
  have c5 : Cov Rb 27094140 180448380 := Cov.congr p5.2 (by decide +kernel) (by decide +kernel)
  intro n h1 h2
  exact (c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5)))))) n (by omega) (by omega) h1 h2

end OMA.Q1B

theorem oeis_a366274_R1_H2_R1_H2_case1Proof : OMA.R_oeis_a366274_R1_H2_R1_H2_R1.H1 := by
  intro x _ h1 h2
  exact OMA.Q1B.main x h1 h2

end OMACombCase1


namespace OMACombCase2


/-! Finite range of the Rosser-Schoenfeld bound pi(x) <= x / log x (1 + 3 / (2 log x)) for 599 <= x < 178482302, checked by a kernel-evaluated wheel-30 sieve (sound and complete, with SWAR
popcounts) and explicit logarithm certificates of the form 2 ^ e <= y ^ 64. -/

namespace OMA.Q1B


/-! Geometric bit patterns -/

/-- bits `0, p, 2p, ..., p (k-1)` -/
def gs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * gs p k

/-- fast closed form of `gs` -/
def gsF (p k : ℕ) : ℕ := (2 ^ (p * k) - 1) / (2 ^ p - 1)

lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [Nat.mul_succ, pow_add, ← ih]
    zify [h1]
    ring

lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k := by
  have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  unfold gsF
  rw [← gs_mul p k, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k) := by
  induction k generalizing i with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hp.ne')]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hp]
      · have : ¬ p ∣ i := fun hd => absurd (Nat.le_of_dvd hi hd) (by omega)
        simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi.ne'), this]
    · rw [ih]
      have hpi : p ≤ i := by omega
      have e : i = (i - p) + p := by omega
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hl⟩
        refine ⟨?_, ?_⟩
        · rw [e]; exact dvd_add hd dvd_rfl
        · rw [Nat.mul_succ]; omega
      · rintro ⟨hd, hl⟩
        refine ⟨(Nat.dvd_sub_iff_left hpi dvd_rfl).mpr hd, ?_⟩
        rw [Nat.mul_succ] at hl; omega

/-! Marks of one sieving prime in a residue class segment -/

/-- first index `i0` with `p ∣ a + 30 * i0`, given `u` with `30 * u = 1 mod p` -/
def i0 (a p u : ℕ) : ℕ := (p - a % p) * u % p

/-- marks the indices `i < S` with `i0 ≤ i` and `p ∣ i - i0` -/
def mk (a S p u : ℕ) : ℕ :=
  if i0 a p u < S then gsF p ((S - 1 - i0 a p u) / p + 1) <<< i0 a p u else 0

lemma testBit_mk {a S p u i : ℕ} (hp : 0 < p) (hi : i < S) :
    (mk a S p u).testBit i = decide (i0 a p u ≤ i ∧ p ∣ i - i0 a p u) := by
  unfold mk
  split_ifs with h
  · rw [Nat.testBit_shiftLeft, gsF_eq hp, testBit_gs hp]
    by_cases h2 : i0 a p u ≤ i
    · have hlt : i - i0 a p u < p * ((S - 1 - i0 a p u) / p + 1) := by
        have := Nat.lt_mul_div_succ (S - 1 - i0 a p u) hp
        omega
      simp [h2, hlt]
    · simp [h2]
  · simp
    omega

/-- the sieve: or of all marks -/
def sv (a S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | q :: qs, acc => sv a S qs (acc ||| mk a S q.1 q.2)

lemma testBit_sv (a S i : ℕ) (L : List (ℕ × ℕ)) (acc : ℕ) :
    (sv a S L acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ q ∈ L, (mk a S q.1 q.2).testBit i = true := by
  induction L generalizing acc with
  | nil => simp [sv]
  | cons q qs ih =>
    simp only [sv, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

/-! Arithmetic of the first index -/

lemma dvd_i0 {a p u : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1) :
    p ∣ a + 30 * i0 a p u := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hu, Nat.cast_one]
  have h2 : ((p - a % p : ℕ) : ZMod p) = - (a : ZMod p) := by
    rw [Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  unfold i0
  push_cast [ZMod.natCast_mod] at h1 ⊢
  rw [h2]
  linear_combination (-(a : ZMod p)) * h1

lemma i0_lt {a p u : ℕ} (hp : 0 < p) : i0 a p u < p := Nat.mod_lt _ hp

lemma marked_of_dvd {a p u i : ℕ} (hp : p.Prime) (hu : 30 * u % p = 1)
    (hd : p ∣ a + 30 * i) : i0 a p u ≤ i ∧ p ∣ i - i0 a p u := by
  have hp0 := hp.pos
  have h0 := dvd_i0 (a := a) hp0 hu
  have hcast : ((i : ℕ) : ZMod p) = ((i0 a p u : ℕ) : ZMod p) := by
    have e1 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have e2 := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    have h1 : ((30 * u : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hu, Nat.cast_one]
    push_cast at e1 e2 h1
    linear_combination (u : ZMod p) * e1 - (u : ZMod p) * e2 - ((i : ZMod p) - (i0 a p u : ZMod p)) * h1 + ((i : ZMod p) - (i0 a p u : ZMod p))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i0_lt hp0)] at hcast
  rw [← hcast]
  exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod i⟩

lemma dvd_of_marked {a p u i : ℕ} (hp : 0 < p) (hu : 30 * u % p = 1)
    (h : i0 a p u ≤ i ∧ p ∣ i - i0 a p u) : p ∣ a + 30 * i := by
  have h0 := dvd_i0 (a := a) hp hu
  have e : a + 30 * i = (a + 30 * i0 a p u) + 30 * (i - i0 a p u) := by
    have := h.1; zify [this]; ring
  rw [e]
  exact dvd_add h0 (dvd_mul_of_dvd_right h.2 _)

/-! Exactness of the class sieve -/

theorem sieve_iff {a S B : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    {i : ℕ} (hi : i < S) :
    (a + 30 * i).Prime ↔ (sv a S L 0).testBit i = false := by
  constructor
  · intro hpr
    by_contra hm
    rw [Bool.not_eq_false, testBit_sv] at hm
    rcases hm with hm | ⟨q, hq, hm⟩
    · simp at hm
    obtain ⟨hu, h2, hlt⟩ := hL q hq
    rw [testBit_mk (by omega) hi, decide_eq_true_eq] at hm
    have hd := dvd_of_marked (by omega) hu hm
    rcases hpr.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · intro hm
    by_contra hnp
    have hn0 : 0 < a + 30 * i := by omega
    have hq := Nat.minFac_prime (n := a + 30 * i) (by omega)
    have hqd := Nat.minFac_dvd (a + 30 * i)
    have hsq := Nat.minFac_sq_le_self hn0 hnp
    set q := (a + 30 * i).minFac with hqdef
    have hcop : Nat.Coprime (a + 30 * i) 30 := by
      rw [mul_comm]; exact (Nat.coprime_add_mul_right_left a 30 i).mpr ha
    have hq30 : ¬ q ∣ 30 := by
      intro h
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hqd hcop) h
      exact hq.one_lt.ne' this
    have hq7 : 7 ≤ q := by
      by_contra h7
      have h2 := hq.two_le
      interval_cases q <;> (revert hq hq30; decide)
    have hqB : q ≤ B := by
      by_contra hb
      have : (B + 1) * (B + 1) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨u, hu⟩ := hC q hq hq7 hqB
    have hm2 : (sv a S L 0).testBit i = true := by
      rw [testBit_sv]
      refine Or.inr ⟨(q, u), hu, ?_⟩
      rw [testBit_mk hq.pos hi, decide_eq_true_eq]
      exact marked_of_dvd hq (hL _ hu).1 hqd
    rw [hm] at hm2
    exact absurd hm2 (by simp)

/-! SWAR popcount -/

def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + laneSum w n (x / 2 ^ w)

def mskR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * mskR w n

lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n := by
  rw [gsF_eq (by omega)]
  induction n with
  | zero => simp [gs, mskR]
  | succ n ih => simp only [gs, mskR, ← ih]; ring

def stepS (w n x : ℕ) : ℕ :=
  (x &&& (gsF (2 * w) n * (2 ^ w - 1))) + ((x >>> w) &&& (gsF (2 * w) n * (2 ^ w - 1)))

lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n) := by
  have hw1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := w); omega
  have hw2 : x % 2 ^ w < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt x (Nat.two_pow_pos w); omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, mskR, add_comm (2 ^ w - 1), Nat.testBit_two_pow_mul_add _ hw1,
    add_comm (x % 2 ^ w), Nat.testBit_two_pow_mul_add _ hw2]
  split_ifs with h
  · simp [Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction n generalizing x with
  | zero => simp [laneSum]
  | succ n ih =>
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih (x / 2 ^ (2 * w)), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring

def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => popL k (2 * w) (stepS w (2 ^ k) x)

lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x := by
  induction k with
  | zero => intro w _ x; simp [popL]
  | succ k ih =>
    intro w hw x
    simp only [popL]
    rw [show w * 2 ^ (k + 1) = (2 * w) * 2 ^ k by ring, ih (by omega), laneSum_step hw,
      pow_succ, mul_comm]

lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => intro x; simp [laneSum]
  | succ n ih =>
    intro x
    rw [laneSum, ih, Nat.count_succ']
    simp only [pow_one, Nat.testBit_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

/-- popcount of the low `2 ^ d` bits -/
def pcnt (d y : ℕ) : ℕ := popL d 1 y % 2 ^ (2 ^ d)

lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d) := by
  have h := laneSum_popL d (w := 1) one_pos y
  rw [one_mul] at h
  rw [← laneSum_one_count, ← h]
  simp [laneSum, pcnt]

lemma count_mod_two_pow {k n : ℕ} (hk : k ≤ n) (y : ℕ) :
    Nat.count (fun i => (y % 2 ^ k).testBit i = true) n = Nat.count (fun i => y.testBit i = true) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.count_add]
  have h0 : Nat.count (fun j => (y % 2 ^ k).testBit (k + j) = true) m = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp [Nat.testBit_mod_two_pow]
  rw [h0, add_zero]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

/-- primes in the class `a + 30 i`, `i < k` -/
def G (a k : ℕ) : ℕ := Nat.count (fun i => (a + 30 * i).Prime) k

theorem G_eq_pcnt {a S B d k : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    G a k = pcnt d (((2 ^ S - 1) ^^^ sv a S L 0) % 2 ^ k) := by
  rw [pcnt_eq, count_mod_two_pow hkd, G]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [sieve_iff hL hC hB ha h2a (by omega : i < S), Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [(by omega : i < S)]

/-! Residue classes modulo 30 -/

lemma cls30 (P : ℕ → Prop) [DecidablePred P] (b m : ℕ) :
    Nat.count (fun k => P (b + k)) (30 * m) =
      ∑ r ∈ Finset.range 30, Nat.count (fun i => P (b + r + 30 * i)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 30 * (m + 1) = 30 * m + 30 by ring, Nat.count_add, ih,
      Nat.count_eq_card_filter_range (p := fun k => P (b + (30 * m + k))) 30, Finset.card_filter]
    simp only [Nat.count_succ, Finset.sum_add_distrib, Nat.add_left_cancel_iff]
    exact Finset.sum_congr rfl (fun r _ => by rw [show b + (30 * m + r) = b + r + 30 * m by ring])

lemma zc {b d r : ℕ} (hd : 1 < d) (hdb : d ∣ b) (hdr : d ∣ r) (hd30 : d ∣ 30) (hd5 : d ≤ 5) (h30 : 30 ≤ b) (m : ℕ) :
    Nat.count (fun i => (b + r + 30 * i).Prime) m = 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hp
  have hdd : d ∣ b + r + 30 * i := dvd_add (dvd_add hdb hdr) (dvd_mul_of_dvd_left hd30 _)
  rcases hp.eq_one_or_self_of_dvd _ hdd with h | h <;> omega

lemma count_classes (b m : ℕ) (hb : 30 ∣ b) (h : 30 ≤ b) :
    Nat.count Nat.Prime (b + 30 * m) = Nat.count Nat.Prime b +
      (G (b + 1) m + G (b + 7) m + G (b + 11) m + G (b + 13) m + G (b + 17) m +
        G (b + 19) m + G (b + 23) m + G (b + 29) m) := by
  rw [Nat.count_add, cls30]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, G]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 0)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 2)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 3)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 4)]
  rw [zc (d := 5) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 5)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 6)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 8)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 9)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 10)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 12)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 14)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 15)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 16)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 18)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 20)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 21)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 22)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 24)]
  rw [zc (d := 5) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 25)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 26)]
  rw [zc (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 27)]
  rw [zc (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) (by norm_num) (by norm_num) (by norm_num) h m (r := 28)]
  ring

/-- sieve count of one class, prefix `k` -/
def cc (N S d : ℕ) (L : List (ℕ × ℕ)) (k r : ℕ) : ℕ := pcnt d (((2 ^ S - 1) ^^^ sv (N + r) S L 0) % 2 ^ k)

/-- primes in `[N, N + 30 k)` by the sieve -/
def wv (N S d : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  cc N S d L k 1 + cc N S d L k 7 + cc N S d L k 11 + cc N S d L k 13 + cc N S d L k 17 +
    cc N S d L k 19 + cc N S d L k 23 + cc N S d L k 29

theorem win_eq {N S B d k : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N)
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : N + 30 + 30 * S ≤ (B + 1) * (B + 1)) (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    Nat.count Nat.Prime (N + 30 * k) = Nat.count Nat.Prime N + wv N S d L k := by
  rw [count_classes N k hN h30]
  obtain ⟨t, rfl⟩ := hN
  have key : ∀ r, r < 30 → Nat.Coprime r 30 →
      G (30 * t + r) k = cc (30 * t) S d L k r := by
    intro r hr hcop
    apply G_eq_pcnt (B := B) _ hC (by omega) _ (by omega) hkS hkd
    · intro q hq; have := hL q hq; omega
    · rw [show 30 * t + r = r + t * 30 by ring]
      exact (Nat.coprime_add_mul_right_left r 30 t).mpr hcop
  rw [key 1 (by norm_num) (by norm_num), key 7 (by norm_num) (by norm_num),
    key 11 (by norm_num) (by norm_num), key 13 (by norm_num) (by norm_num),
    key 17 (by norm_num) (by norm_num), key 19 (by norm_num) (by norm_num),
    key 23 (by norm_num) (by norm_num), key 29 (by norm_num) (by norm_num)]
  rfl

/-! Trial division -/

def tdAux (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else (n % d != 0) && tdAux n (d + 1) f

def isPrimeTD (n : ℕ) : Bool := decide (2 ≤ n) && tdAux n 2 n

lemma tdAux_true {n d f : ℕ} (h : tdAux n d f = true) {q : ℕ} (hdq : d ≤ q) (hq : q * q ≤ n)
    (hqf : q < d + f) : ¬ q ∣ n := by
  induction f generalizing d with
  | zero => omega
  | succ f ih =>
    simp only [tdAux] at h
    split_ifs at h with h1
    · have : d * d ≤ q * q := Nat.mul_le_mul hdq hdq
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdq with rfl | hlt
      · exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih h.2 hlt (by omega)

lemma tdAux_of_prime {n : ℕ} (hn : n.Prime) : ∀ f d, 2 ≤ d → tdAux n d f = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [tdAux]
    split_ifs with h1
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (by omega)⟩
      intro hm
      have hdv := Nat.dvd_of_mod_eq_zero hm
      rcases hn.eq_one_or_self_of_dvd d hdv with h | h
      · omega
      · subst h; nlinarith

lemma isPrimeTD_iff (n : ℕ) : isPrimeTD n = true ↔ n.Prime := by
  unfold isPrimeTD
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hq := Nat.minFac_prime (n := n) (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hq2 := hq.two_le
    have hqn : n.minFac < 2 + n := by
      have := Nat.minFac_le (n := n) (by omega); omega
    exact tdAux_true h.2 hq2 (by rw [← sq]; exact hsq) hqn (Nat.minFac_dvd n)
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, tdAux_of_prime h n 2 le_rfl⟩

/-! Covering framework -/

def Cov (R : ℕ → Prop) (a b : ℕ) : Prop := ∀ m, a ≤ m → m < b → R m

lemma Cov.refl (R : ℕ → Prop) (a : ℕ) : Cov R a a := fun m h1 h2 => absurd h2 (by omega)

lemma Cov.congr {R : ℕ → Prop} {a b a' b' : ℕ} (h : Cov R a b) (ha : a = a') (hb : b = b') :
    Cov R a' b' := ha ▸ hb ▸ h

lemma Cov.trans {R : ℕ → Prop} {a b c : ℕ} (h1 : Cov R a b) (h2 : Cov R b c) : Cov R a c := by
  intro m ha hc
  by_cases hb : m < b
  · exact h1 m ha hb
  · exact h2 m (by omega) hc

/-- `ok` is sound for `R` with key `κ` -/
def Sound (R : ℕ → Prop) (κ : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ x c x' c', x ≤ x' → Nat.count Nat.Prime x = c → Nat.count Nat.Prime x' = c' →
    ok x c x' c' = true → Cov R (κ x c) (κ x' c')

/-- a runner covering `[x, x + D)` from a base count -/
def RunOK (R : ℕ → Prop) (κ : ℕ → ℕ → ℕ) (D : ℕ) (P : ℕ → Prop) (run : ℕ → ℕ → Bool × ℕ) : Prop :=
  ∀ x c, P x → Nat.count Nat.Prime x = c → (run x c).1 = true →
    Nat.count Nat.Prime (x + D) = (run x c).2 ∧ Cov R (κ x c) (κ (x + D) (run x c).2)

theorem multi {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {D : ℕ} {P : ℕ → Prop} {run : ℕ → ℕ → Bool × ℕ}
    (hr : RunOK R κ D P run) (X0 : ℕ) (Bs : List ℕ) (n : ℕ) (hP : ∀ w < n, P (X0 + D * w))
    (hw : ∀ w < n, (run (X0 + D * w) (Bs.getD w 0)).1 = true ∧
      (run (X0 + D * w) (Bs.getD w 0)).2 = Bs.getD (w + 1) 0)
    (h0 : Nat.count Nat.Prime X0 = Bs.getD 0 0) :
    Nat.count Nat.Prime (X0 + D * n) = Bs.getD n 0 ∧
      Cov R (κ X0 (Bs.getD 0 0)) (κ (X0 + D * n) (Bs.getD n 0)) := by
  induction n with
  | zero => simpa using ⟨h0, Cov.refl R _⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun w hw' => hP w (by omega)) (fun w hw' => hw w (by omega))
    obtain ⟨hw1, hw2⟩ := hw n (by omega)
    obtain ⟨h1, h2⟩ := hr _ _ (hP n (by omega)) ih1 hw1
    rw [hw2, show X0 + D * n + D = X0 + D * (n + 1) by ring] at h1 h2
    exact ⟨h1, ih2.trans h2⟩

/-! Runner 0: trial division, step 1 -/

def run0 (ok : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool → Bool × ℕ
  | _, c, 0, acc => (acc, c)
  | x, c, f + 1, acc =>
    run0 ok (x + 1) (c + if isPrimeTD x then 1 else 0) f
      (acc && ok x c (x + 1) (c + if isPrimeTD x then 1 else 0))

lemma run0_spec {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok) :
    ∀ f x c acc, Nat.count Nat.Prime x = c → (run0 ok x c f acc).1 = true →
      acc = true ∧ Nat.count Nat.Prime (x + f) = (run0 ok x c f acc).2 ∧
        Cov R (κ x c) (κ (x + f) (run0 ok x c f acc).2) := by
  intro f
  induction f with
  | zero => intro x c acc hc h; simp only [run0] at h ⊢; exact ⟨h, by simpa using hc, Cov.refl R _⟩
  | succ f ih =>
    intro x c acc hc h
    simp only [run0] at h ⊢
    have hc' : Nat.count Nat.Prime (x + 1) = c + if isPrimeTD x then 1 else 0 := by
      rw [Nat.count_succ, hc]
      by_cases hp : x.Prime
      · simp [hp, (isPrimeTD_iff x).mpr hp]
      · have : isPrimeTD x = false := by
          rcases h' : isPrimeTD x
          · rfl
          · exact absurd ((isPrimeTD_iff x).mp h') hp
        simp [hp, this]
    obtain ⟨hacc, h1, h2⟩ := ih _ _ _ hc' h
    simp only [Bool.and_eq_true] at hacc
    refine ⟨hacc.1, by rw [← h1]; ring_nf, ?_⟩
    have h3 := hs x c (x + 1) _ (by omega) hc hc' hacc.2
    rw [show x + 1 + f = x + (f + 1) by ring] at h2
    exact h3.trans h2

theorem run0_ok {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    (D : ℕ) : RunOK R κ D (fun _ => True) (fun x c => run0 ok x c D true) := by
  intro x c _ hc h
  obtain ⟨_, h1, h2⟩ := run0_spec hs D x c true hc h
  exact ⟨h1, h2⟩

/-! Runner W: class sieve windows -/

def runW (ok : ℕ → ℕ → ℕ → ℕ → Bool) (N S d g : ℕ) (L : List (ℕ × ℕ)) (base : ℕ) :
    ℕ → ℕ → ℕ → Bool → Bool × ℕ
  | _, c, 0, acc => (acc, c)
  | j, c, f + 1, acc =>
    runW ok N S d g L base (j + 1) (base + wv N S d L (g * (j + 1))) f
      (acc && ok (N + 30 * g * j) c (N + 30 * g * (j + 1)) (base + wv N S d L (g * (j + 1))))

/-- hypotheses on the sieving data -/
def DataOK (N S B : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N) ∧
    (∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L) ∧ N + 30 + 30 * S ≤ (B + 1) * (B + 1)

lemma runW_spec {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    {N S B d g : ℕ} {L : List (ℕ × ℕ)} {base : ℕ} (hN : 30 ∣ N) (h30 : 30 ≤ N)
    (hD : DataOK N S B L) (hSd : S ≤ 2 ^ d) (hbase : Nat.count Nat.Prime N = base) :
    ∀ f j c acc, g * (j + f) ≤ S → Nat.count Nat.Prime (N + 30 * g * j) = c →
      (runW ok N S d g L base j c f acc).1 = true →
      acc = true ∧ Nat.count Nat.Prime (N + 30 * g * (j + f)) = (runW ok N S d g L base j c f acc).2 ∧
        Cov R (κ (N + 30 * g * j) c) (κ (N + 30 * g * (j + f)) (runW ok N S d g L base j c f acc).2) := by
  intro f
  induction f with
  | zero => intro j c acc _ hc h; simp only [runW] at h ⊢; exact ⟨h, by simpa using hc, Cov.refl R _⟩
  | succ f ih =>
    intro j c acc hS hc h
    simp only [runW] at h ⊢
    have hk : g * (j + 1) ≤ S := le_trans (Nat.mul_le_mul_left _ (by omega)) hS
    have hc' : Nat.count Nat.Prime (N + 30 * g * (j + 1)) = base + wv N S d L (g * (j + 1)) := by
      rw [show N + 30 * g * (j + 1) = N + 30 * (g * (j + 1)) by ring, ← hbase]
      exact win_eq hN h30 hD.1 hD.2.1 hD.2.2 hk (hk.trans hSd)
    obtain ⟨hacc, h1, h2⟩ := ih (j + 1) _ _ (by rw [show j + 1 + f = j + (f + 1) by ring]; exact hS) hc' h
    simp only [Bool.and_eq_true] at hacc
    refine ⟨hacc.1, by rw [← h1, show j + 1 + f = j + (f + 1) by ring], ?_⟩
    have h3 := hs _ c _ _ (by nlinarith) hc hc' hacc.2
    rw [show j + 1 + f = j + (f + 1) by ring] at h2
    exact h3.trans h2

theorem runW_ok {R : ℕ → Prop} {κ : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Bool} (hs : Sound R κ ok)
    {S B d g : ℕ} {L : List (ℕ × ℕ)} (hSd : S ≤ 2 ^ d) (hg : g * (S / g) = S) :
    RunOK R κ (30 * S) (fun x => 30 ∣ x ∧ 30 ≤ x ∧ DataOK x S B L)
      (fun x c => runW ok x S d g L c 0 c (S / g) true) := by
  intro x c ⟨hx, h30, hD⟩ hc h
  obtain ⟨_, h1, h2⟩ := runW_spec hs hx h30 hD hSd hc (S / g) 0 c true (by rw [zero_add, hg])
    (by simpa using hc) h
  have e : x + 30 * g * (0 + S / g) = x + 30 * S := by rw [zero_add, mul_assoc, hg]
  rw [e] at h1 h2
  simp only [mul_zero, add_zero] at h2
  exact ⟨h1, h2⟩

lemma compl_of_eq {L : List (ℕ × ℕ)} {B : ℕ}
    (h : L.map Prod.fst = (List.range (B + 1)).filter (fun q => decide (7 ≤ q) && isPrimeTD q)) :
    ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L := by
  intro q hq h7 hB
  have hm : q ∈ L.map Prod.fst := by
    rw [h, List.mem_filter, List.mem_range]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h7, (isPrimeTD_iff q).mpr hq⟩
  obtain ⟨⟨a, u⟩, hmem, hq'⟩ := List.mem_map.mp hm
  simp only at hq'
  subst hq'
  exact ⟨u, hmem⟩

lemma dataOK_of {N0 N S B : ℕ} {L : List (ℕ × ℕ)}
    (h1 : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N0) (hN : N0 ≤ N)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : N + 30 + 30 * S ≤ (B + 1) * (B + 1)) : DataOK N S B L :=
  ⟨fun q hq => by have := h1 q hq; omega, hC, hB⟩


/-! Real-analysis helpers -/

lemma div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) : a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hla : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hlb : 1 ≤ Real.log b := le_trans hla (Real.log_le_log (by linarith) hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a)
    have e : a * (b / a - 1) = b - a := by field_simp
    linarith
  nlinarith

lemma log_ge_log2 {y e q : ℕ} (hy : 0 < y) (h : 2 ^ e ≤ y ^ q) (hq : 0 < q) :
    (e : ℝ) * Real.log 2 / q ≤ Real.log y := by
  have h1 : ((2 : ℝ) ^ e) ≤ (y : ℝ) ^ q := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  rw [div_le_iff₀ (by exact_mod_cast hq)]
  linarith

lemma log_ge_cert {y : ℕ} (hy : 0 < y) :
    (Nat.log2 (y ^ 64) : ℝ) * 0.6931471803 / 64 ≤ Real.log y := by
  have h := log_ge_log2 hy (Nat.log2_self_le (by positivity)) (by norm_num : 0 < 64)
  have h2 := Real.log_two_gt_d9
  have : (Nat.log2 (y ^ 64) : ℝ) * 0.6931471803 ≤ (Nat.log2 (y ^ 64) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  push_cast at h ⊢
  linarith

lemma log_le_cert {y : ℕ} (hy : 0 < y) :
    Real.log y ≤ ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * 0.6931471808 / 64 := by
  have h1 : ((y : ℝ)) ^ 64 ≤ (2 : ℝ) ^ (Nat.log2 (y ^ 64) + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := y ^ 64)).le
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  have : ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log2 (y ^ 64) + 1 : ℕ) : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h3.le (by positivity)
  push_cast at h2 this ⊢
  linarith

lemma div_log_sq_mono {a b : ℝ} (ha : 9 ≤ a) (hab : a ≤ b) :
    a / Real.log a ^ 2 ≤ b / Real.log b ^ 2 := by
  have hsa : 3 ≤ Real.sqrt a := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ha
  have hm := div_log_mono hsa (Real.sqrt_le_sqrt hab)
  have hla : Real.log (Real.sqrt a) = Real.log a / 2 := Real.log_sqrt (by linarith)
  have hlb : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt (by linarith)
  have hpos : 0 < Real.log (Real.sqrt a) := by
    have := Real.log_le_log (by norm_num) hsa
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) hpos.le) hm 2
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hla, hlb] at hsq
  have e1 : a / (Real.log a / 2) ^ 2 = 4 * (a / Real.log a ^ 2) := by ring
  have e2 : b / (Real.log b / 2) ^ 2 = 4 * (b / Real.log b ^ 2) := by ring
  rw [e1, e2] at hsq
  linarith
/-! The finite hypothesis -/

def Rb (m : ℕ) : Prop := 599 ≤ m → m < 178482302 →
  (Nat.primeCounting m : ℝ) ≤ (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m))

def okB (x _c x' c' : ℕ) : Bool :=
  decide (x' ≤ 599) || (decide (9 ≤ x) &&
    decide (2 * c' * ((Nat.log2 (x ^ 64) + 1) * 6931471808) ^ 2 ≤
      2 * x * ((Nat.log2 (x ^ 64) + 1) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2))

lemma soundB : Sound Rb (fun x _ => x) okB := by
  intro x c x' c' hxx' _ hc' hok m hm1 hm2 h599 hlt
  simp only at hm1 hm2
  simp only [okB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | ⟨h9, hcert⟩
  · omega
  have hpc : (Nat.primeCounting m : ℝ) ≤ (c' : ℝ) := by
    rw [← hc', Nat.primeCounting, Nat.primeCounting', Nat.cast_le]
    exact Nat.count_monotone _ (by omega)
  obtain ⟨e, he⟩ : ∃ e, e = Nat.log2 (x ^ 64) := ⟨_, rfl⟩
  rw [← he] at hcert
  have hU := log_le_cert (y := x) (by omega)
  rw [← he] at hU
  set U := ((e + 1 : ℕ) : ℝ) * 0.6931471808 / 64 with hUdef
  have hx9 : (9 : ℝ) ≤ x := by exact_mod_cast h9
  have hxm : (x : ℝ) ≤ m := by exact_mod_cast (show x ≤ m by omega)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLm : 0 < Real.log m := Real.log_pos (by linarith)
  -- f(m) ≥ f(x)
  have hm1' := div_log_mono (by linarith) hxm
  have hm2' := div_log_sq_mono hx9 hxm
  have hfm : (x : ℝ) / Real.log x + 3 / 2 * ((x : ℝ) / Real.log x ^ 2) ≤
      (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m)) := by
    have : (m : ℝ) / Real.log m * (1 + 3 / (2 * Real.log m)) =
        (m : ℝ) / Real.log m + 3 / 2 * ((m : ℝ) / Real.log m ^ 2) := by field_simp
    rw [this]; linarith
  -- f(x) ≥ x / U + 1.5 x / U ^ 2 ≥ c'
  have hUpos : 0 < U := lt_of_lt_of_le hLx hU
  have h1 : (x : ℝ) / U ≤ (x : ℝ) / Real.log x := div_le_div_of_nonneg_left (by positivity) hLx hU
  have h2 : (x : ℝ) / U ^ 2 ≤ (x : ℝ) / Real.log x ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hLx.le hU 2)
  have hcR : 2 * (c' : ℝ) * (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2 ≤
      2 * x * (((e + 1 : ℕ) : ℝ) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2 := by
    exact_mod_cast hcert
  have h3 : (c' : ℝ) ≤ (x : ℝ) / U + 3 / 2 * ((x : ℝ) / U ^ 2) := by
    have hU' : U = (((e + 1 : ℕ) : ℝ) * 6931471808) / 640000000000 := by rw [hUdef]; ring
    rw [hU']
    have hp : 0 < (((e + 1 : ℕ) : ℝ) * 6931471808) := by positivity
    rw [div_div_eq_mul_div, div_pow, div_div_eq_mul_div]
    rw [show (x : ℝ) * 640000000000 / (((e + 1 : ℕ) : ℝ) * 6931471808) + 3 / 2 *
        ((x : ℝ) * 640000000000 ^ 2 / (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2) =
        (2 * x * (((e + 1 : ℕ) : ℝ) * 6931471808) * 640000000000 + 3 * x * 640000000000 ^ 2) /
          (2 * (((e + 1 : ℕ) : ℝ) * 6931471808) ^ 2) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith


set_option maxRecDepth 100000 in
def L89 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3)]
set_option maxRecDepth 100000 in
def L127 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72)]
set_option maxRecDepth 100000 in
def L1249 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565),(1009,370),(1013,439),(1019,34),(1021,987),(1031,653),(1033,792),(1039,381),(1049,35),(1051,1016),(1061,672),(1063,815),(1069,392),(1087,616),(1091,691),(1093,838),(1097,256),(1103,478),(1109,37),(1117,633),(1123,861),(1129,414),(1151,729),(1153,884),(1163,504),(1171,1132),(1181,748),(1187,277),(1193,517),(1201,1161),(1213,930),(1217,284),(1223,530),(1229,41),(1231,1190),(1237,701),(1249,458)]
set_option maxRecDepth 100000 in
def L13441 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565),(1009,370),(1013,439),(1019,34),(1021,987),(1031,653),(1033,792),(1039,381),(1049,35),(1051,1016),(1061,672),(1063,815),(1069,392),(1087,616),(1091,691),(1093,838),(1097,256),(1103,478),(1109,37),(1117,633),(1123,861),(1129,414),(1151,729),(1153,884),(1163,504),(1171,1132),(1181,748),(1187,277),(1193,517),(1201,1161),(1213,930),(1217,284),(1223,530),(1229,41),(1231,1190),(1237,701),(1249,458),(1259,42),(1277,298),(1279,469),(1283,556),(1289,43),(1291,1248),(1297,735),(1301,824),(1303,999),(1307,305),(1319,44),(1321,1277),(1327,752),(1361,862),(1367,319),(1373,595),(1381,1335),(1399,513),(1409,47),(1423,1091),(1427,333),(1429,524),(1433,621),(1439,48),(1447,820),(1451,919),(1453,1114),(1459,535),(1471,1422),(1481,938),(1483,1137),(1487,347),(1489,546),(1493,647),(1499,50),(1511,957),(1523,660),(1531,1480),(1543,1183),(1549,568),(1553,673),(1559,52),(1567,888),(1571,995),(1579,579),(1583,686),(1597,905),(1601,1014),(1607,375),(1609,590),(1613,699),(1619,54),(1621,1567),(1627,922),(1637,382),(1657,939),(1663,1275),(1667,389),(1669,612),(1693,1298),(1697,396),(1699,623),(1709,57),(1721,1090),(1723,1321),(1733,751),(1741,1683),(1747,990),(1753,1344),(1759,645),(1777,1007),(1783,1367),(1787,417),(1789,656),(1801,1741),(1811,1147),(1823,790),(1831,1770),(1847,431),(1861,1799),(1867,1058),(1871,1185),(1873,1436),(1877,438),(1879,689),(1889,63),(1901,1204),(1907,445),(1913,829),(1931,1223),(1933,1482),(1949,65),(1951,1886),(1973,855),(1979,66),(1987,1126),(1993,1528),(1997,466),(1999,733),(2003,868),(2011,1944),(2017,1143),(2027,473),(2029,744),(2039,68),(2053,1574),(2063,894),(2069,69),(2081,1318),(2083,1597),(2087,487),(2089,766),(2099,70),(2111,1337),(2113,1620),(2129,71),(2131,2060),(2137,1211),(2141,1356),(2143,1643),(2153,933),(2161,2089),(2179,799),(2203,1689),(2207,515),(2213,959),(2221,2147),(2237,522),(2239,821),(2243,972),(2251,2176),(2267,529),(2269,832),(2273,985),(2281,2205),(2287,1296),(2293,1758),(2297,536),(2309,77),(2311,2234),(2333,1011),(2339,78),(2341,2263),(2347,1330),(2351,1489),(2357,550),(2371,2292),(2377,1347),(2381,1508),(2383,1827),(2389,876),(2393,1037),(2399,80),(2411,1527),(2417,564),(2423,1050),(2437,1381),(2441,1546),(2447,571),(2459,82),(2467,1398),(2473,1896),(2477,578),(2503,1919),(2521,2437),(2531,1603),(2539,931),(2543,1102),(2549,85),(2551,2466),(2557,1449),(2579,86),(2591,1641),(2593,1988),(2609,87),(2617,1483),(2621,1660),(2633,1141),(2647,1500),(2657,620),(2659,975),(2663,1154),(2671,2582),(2677,1517),(2683,2057),(2687,627),(2689,986),(2693,1167),(2699,90),(2707,1534),(2711,1717),(2713,2080),(2719,997),(2729,91),(2731,2640),(2741,1736),(2749,1008),(2753,1193),(2767,1568),(2777,648),(2789,93),(2791,2698),(2797,1585),(2801,1774),(2803,2149),(2819,94),(2833,2172),(2837,662),(2843,1232),(2851,2756),(2857,1619),(2861,1812),(2879,96),(2887,1636),(2897,676),(2903,1258),(2909,97),(2917,1653),(2927,683),(2939,98),(2953,2264),(2957,690),(2963,1284),(2969,99),(2971,2872),(2999,100),(3001,2901),(3011,1907),(3019,1107),(3023,1310),(3037,1721),(3041,1926),(3049,1118),(3061,2959),(3067,1738),(3079,1129),(3083,1336),(3089,103),(3109,1140),(3119,104),(3121,3017),(3137,732),(3163,2425),(3167,739),(3169,1162),(3181,3075),(3187,1806),(3191,2021),(3203,1388),(3209,107),(3217,1823),(3221,2040),(3229,1184),(3251,2059),(3253,2494),(3257,760),(3259,1195),(3271,3162),(3299,110),(3301,3191),(3307,1874),(3313,2540),(3319,1217),(3323,1440),(3329,111),(3331,3220),(3343,2563),(3347,781),(3359,112),(3361,3249),(3371,2135),(3373,2586),(3389,113),(3391,3278),(3407,795),(3413,1479),(3433,2632),(3449,115),(3457,1959),(3461,2192),(3463,2655),(3467,809),(3469,1272),(3491,2211),(3499,1283),(3511,3394),(3517,1993),(3527,823),(3529,1294),(3533,1531),(3539,118),(3541,3423),(3547,2010),(3557,830),(3559,1305),(3571,3452),(3581,2268),(3583,2747),(3593,1557),(3607,2044),(3613,2770),(3617,844),(3623,1570),(3631,3510),(3637,2061),(3643,2793),(3659,122),(3671,2325),(3673,2816),(3677,858),(3691,3568),(3697,2095),(3701,2344),(3709,1360),(3719,124),(3727,2112),(3733,2862),(3739,1371),(3761,2382),(3767,879),(3769,1382),(3779,126),(3793,2908),(3797,886),(3803,1648),(3821,2420),(3823,2931),(3833,1661),(3847,2180),(3851,2439),(3853,2954),(3863,1674),(3877,2197),(3881,2458),(3889,1426),(3907,2214),(3911,2477),(3917,914),(3919,1437),(3923,1700),(3929,131),(3931,3800),(3943,3023),(3947,921),(3967,2248),(3989,133),(4001,2534),(4003,3069),(4007,935),(4013,1739),(4019,134),(4021,3887),(4027,2282),(4049,135),(4051,3916),(4057,2299),(4073,1765),(4079,136),(4091,2591),(4093,3138),(4099,1503),(4111,3974),(4127,963),(4129,1514),(4133,1791),(4139,138),(4153,3184),(4157,970),(4159,1525),(4177,2367),(4201,4061),(4211,2667),(4217,984),(4219,1547),(4229,141),(4231,4090),(4241,2686),(4243,3253),(4253,1843),(4259,142),(4261,4119),(4271,2705),(4273,3276),(4283,1856),(4289,143),(4297,2435),(4327,2452),(4337,1012),(4339,1591),(4349,145),(4357,2469),(4363,3345),(4373,1895),(4391,2781),(4397,1026),(4409,147),(4421,2800),(4423,3391),(4441,4293),(4447,2520),(4451,2819),(4457,1040),(4463,1934),(4481,2838),(4483,3437),(4493,1947),(4507,2554),(4513,3460),(4517,1054),(4519,1657),(4523,1960),(4547,1061),(4549,1668),(4561,4409),(4567,2588),(4583,1986),(4591,4438),(4597,2605),(4603,3529),(4621,4467),(4637,1082),(4639,1701),(4643,2012),(4649,155),(4651,4496),(4657,2639),(4663,3575),(4673,2025),(4679,156),(4691,2971),(4703,2038),(4721,2990),(4723,3621),(4729,1734),(4733,2051),(4751,3009),(4759,1745),(4783,3667),(4787,1117),(4789,1756),(4793,2077),(4799,160),(4801,4641),(4813,3690),(4817,1124),(4831,4670),(4861,4699),(4871,3085),(4877,1138),(4889,163),(4903,3759),(4909,1800),(4919,164),(4931,3123),(4933,3782),(4937,1152),(4943,2142),(4951,4786),(4957,2809),(4967,1159),(4969,1822),(4973,2155),(4987,2826),(4993,3828),(4999,1833),(5003,2168),(5009,167),(5011,4844),(5021,3180),(5023,3851),(5039,168),(5051,3199),(5059,1855),(5077,2877),(5081,3218),(5087,1187),(5099,170),(5101,4931),(5107,2894),(5113,3920),(5119,1877),(5147,1201),(5153,2233),(5167,2928),(5171,3275),(5179,1899),(5189,173),(5197,2945),(5209,1910),(5227,2962),(5231,3313),(5233,4012),(5237,1222),(5261,3332),(5273,2285),(5279,176),(5281,5105),(5297,1236),(5303,2298),(5309,177),(5323,4081),(5333,2311),(5347,3030),(5351,3389),(5381,3408),(5387,1257),(5393,2337),(5399,180),(5407,3064),(5413,4150),(5417,1264),(5419,1987),(5431,5250),(5437,3081),(5441,3446),(5443,4173),(5449,1998),(5471,3465),(5477,1278),(5479,2009),(5483,2376),(5501,3484),(5503,4219),(5507,1285),(5519,184),(5521,5337),(5527,3132),(5531,3503),(5557,3149),(5563,4265),(5569,2042),(5573,2415),(5581,5395),(5591,3541),(5623,4311),(5639,188),(5641,5453),(5647,3200),(5651,3579),(5653,4334),(5657,1320),(5659,2075),(5669,189),(5683,4357),(5689,2086),(5693,2467),(5701,5511),(5711,3617),(5717,1334),(5737,3251),(5741,3636),(5743,4403),(5749,2108),(5779,2119),(5783,2506),(5791,5598),(5801,3674),(5807,1355),(5813,2519),(5821,5627),(5827,3302),(5839,2141),(5843,2532),(5849,195),(5851,5656),(5857,3319),(5861,3712),(5867,1369),(5869,2152),(5879,196),(5881,5685),(5897,1376),(5903,2558),(5923,4541),(5927,1383),(5939,198),(5953,4564),(5981,3788),(5987,1397),(6007,3404),(6011,3807),(6029,201),(6037,3421),(6043,4633),(6047,1411),(6053,2623),(6067,3438),(6073,4656),(6079,2229),(6089,203),(6091,5888),(6101,3864),(6113,2649),(6121,5917),(6131,3883),(6133,4702),(6143,2662),(6151,5946),(6163,4725),(6173,2675),(6197,1446),(6199,2273),(6203,2688),(6211,6004),(6217,3523),(6221,3940),(6229,2284),(6247,3540),(6257,1460),(6263,2714),(6269,209),(6271,6062),(6277,3557),(6287,1467),(6299,210),(6301,6091),(6311,3997),(6317,1474),(6323,2740),(6329,211),(6337,3591),(6343,4863),(6353,2753),(6359,212),(6361,6149),(6367,3608),(6373,4886),(6379,2339),(6389,213),(6397,3625),(6421,6207),(6427,3642),(6449,215),(6451,6236),(6469,2372),(6473,2805),(6481,6265),(6491,4111),(6521,4130),(6529,2394),(6547,3710),(6551,4149),(6553,5024),(6563,2844),(6569,219),(6571,6352),(6577,3727),(6581,4168),(6599,220),(6607,3744),(6619,2427),(6637,3761),(6653,2883),(6659,222),(6661,6439),(6673,5116),(6679,2449),(6689,223),(6691,6468),(6701,4244),(6703,5139),(6709,2460),(6719,224),(6733,5162),(6737,1572),(6761,4282),(6763,5185),(6779,226),(6781,6555),(6791,4301),(6793,5208),(6803,2948),(6823,5231),(6827,1593),(6829,2504),(6833,2961),(6841,6613),(6857,1600),(6863,2974),(6869,229),(6871,6642),(6883,5277),(6899,230),(6907,3914),(6911,4377),(6917,1614),(6947,1621),(6949,2548),(6959,232),(6961,6729),(6967,3948),(6971,4415),(6977,1628),(6983,3026),(6991,6758),(6997,3965),(7001,4434),(7013,3039),(7019,234),(7027,3982),(7039,2581),(7043,3052),(7057,3999),(7069,2592),(7079,236),(7103,3078),(7109,237),(7121,4510),(7127,1663),(7129,2614),(7151,4529),(7159,2625),(7177,4067),(7187,1677),(7193,3117),(7207,4084),(7211,4567),(7213,5530),(7219,2647),(7229,241),(7237,4101),(7243,5553),(7247,1691),(7253,3143),(7283,3156),(7297,4135),(7307,1705),(7309,2680),(7321,7077),(7331,4643),(7333,5622),(7349,245),(7351,7106),(7369,2702),(7393,5668),(7411,7164),(7417,4203),(7433,3221),(7451,4719),(7457,1740),(7459,2735),(7477,4237),(7481,4738),(7487,1747),(7489,2746),(7499,250),(7507,4254),(7517,1754),(7523,3260),(7529,251),(7537,4271),(7541,4776),(7547,1761),(7549,2768),(7559,252),(7561,7309),(7573,5806),(7577,1768),(7583,3286),(7589,253),(7591,7338),(7603,5829),(7607,1775),(7621,7367),(7639,2801),(7643,3312),(7649,255),(7669,2812),(7673,3325),(7681,7425),(7687,4356),(7691,4871),(7699,2823),(7703,3338),(7717,4373),(7723,5921),(7727,1803),(7741,7483),(7753,5944),(7757,1810),(7759,2845),(7789,2856),(7793,3377),(7817,1824),(7823,3390),(7829,261),(7841,4966),(7853,3403),(7867,4458),(7873,6036),(7877,1838),(7879,2889),(7883,3416),(7901,5004),(7907,1845),(7919,264),(7927,4492),(7933,6082),(7937,1852),(7949,265),(7951,7686),(7963,6105),(7993,6128),(8009,267),(8011,7744),(8017,4543),(8039,268),(8053,6174),(8059,2955),(8069,269),(8081,5118),(8087,1887),(8089,2966),(8093,3507),(8101,7831),(8111,5137),(8117,1894),(8123,3520),(8147,1901),(8161,7889),(8167,4628),(8171,5175),(8179,2999),(8191,7918),(8209,3010),(8219,274),(8221,7947),(8231,5213),(8233,6312),(8237,1922),(8243,3572),(8263,6335),(8269,3032),(8273,3585),(8287,4696),(8291,5251),(8293,6358),(8297,1936),(8311,8034),(8317,4713),(8329,3054),(8353,6404),(8363,3624),(8369,279),(8377,4747),(8387,1957),(8389,3076),(8419,3087),(8423,3650),(8429,281),(8431,8150),(8443,6473),(8447,1971),(8461,8179),(8467,4798),(8501,5384),(8513,3689),(8521,8237),(8527,4832),(8537,1992),(8539,3131),(8543,3702),(8563,6565),(8573,3715),(8581,8295),(8597,2006),(8599,3153),(8609,287),(8623,6611),(8627,2013),(8629,3164),(8641,8353),(8647,4900),(8663,3754),(8669,289),(8677,4917),(8681,5498),(8689,3186),(8693,3767),(8699,290),(8707,4934),(8713,6680),(8719,3197),(8731,8440),(8737,4951),(8741,5536),(8747,2041),(8753,3793),(8761,8469),(8779,3219),(8783,3806),(8803,6749),(8807,2055),(8819,294),(8821,8527),(8831,5593),(8837,2062),(8839,3241),(8849,295),(8861,5612),(8863,6795),(8867,2069),(8887,5036),(8893,6818),(8923,6841),(8929,3274),(8933,3871),(8941,8643),(8951,5669),(8963,3884),(8969,299),(8971,8672),(8999,300),(9001,8701),(9007,5104),(9011,5707),(9013,6910),(9029,301),(9041,5726),(9043,6933),(9049,3318),(9059,302),(9067,5138),(9091,8788),(9103,6979),(9109,3340),(9127,5172),(9133,7002),(9137,2132),(9151,8846),(9157,5189),(9161,5802),(9173,3975),(9181,8875),(9187,5206),(9199,3373),(9203,3988),(9209,307),(9221,5840),(9227,2153),(9239,308),(9241,8933),(9257,2160),(9277,5257),(9281,5878),(9283,7117),(9293,4027),(9311,5897),(9319,3417),(9323,4040),(9337,5291),(9341,5916),(9343,7163),(9349,3428),(9371,5935),(9377,2188),(9391,9078),(9397,5325),(9403,7209),(9413,4079),(9419,314),(9421,9107),(9431,5973),(9433,7232),(9437,2202),(9439,3461),(9461,5992),(9463,7255),(9467,2209),(9473,4105),(9479,316),(9491,6011),(9497,2216),(9511,9194),(9521,6030),(9533,4131),(9539,318),(9547,5410),(9551,6049),(9587,2237),(9601,9281),(9613,7370),(9619,3527),(9623,4170),(9629,321),(9631,9310),(9643,7393),(9649,3538),(9661,9339),(9677,2258),(9679,3549),(9689,323),(9697,5495),(9719,324),(9721,9397),(9733,7462),(9739,3571),(9743,4222),(9749,325),(9767,2279),(9769,3582),(9781,9455),(9787,5546),(9791,6201),(9803,4248),(9811,9484),(9817,5563),(9829,3604),(9833,4261),(9839,328),(9851,6239),(9857,2300),(9859,3615),(9871,9542),(9883,7577),(9887,2307),(9901,9571),(9907,5614),(9923,4300),(9929,331),(9931,9600),(9941,6296),(9949,3648),(9967,5648),(9973,7646),(10007,2335),(10009,3670),(10037,2342),(10039,3681),(10061,6372),(10067,2349),(10069,3692),(10079,336),(10091,6391),(10093,7738),(10099,3703),(10103,4378),(10111,9774),(10133,4391),(10139,338),(10141,9803),(10151,6429),(10159,3725),(10163,4404),(10169,339),(10177,5767),(10181,6448),(10193,4417),(10211,6467),(10223,4430),(10243,7853),(10247,2391),(10253,4443),(10259,342),(10267,5818),(10271,6505),(10273,7876),(10289,343),(10301,6524),(10303,7899),(10313,4469),(10321,9977),(10331,6543),(10333,7922),(10337,2412),(10343,4482),(10357,5869),(10369,3802),(10391,6581),(10399,3813),(10427,2433),(10429,3824),(10433,4521),(10453,8014),(10457,2440),(10459,3835),(10463,4534),(10477,5937),(10487,2447),(10499,350),(10501,10151),(10513,8060),(10529,351),(10531,10180),(10559,352),(10567,5988),(10589,353),(10597,6005),(10601,6714),(10607,2475),(10613,4599),(10627,6022),(10631,6733),(10639,3901),(10651,10296),(10657,6039),(10663,8175),(10667,2489),(10687,6056),(10691,6771),(10709,357),(10711,10354),(10723,8221),(10729,3934),(10733,4651),(10739,358),(10753,8244),(10771,10412),(10781,6828),(10789,3956),(10799,360),(10831,10470),(10837,6141),(10847,2531),(10853,4703),(10859,362),(10861,10499),(10867,6158),(10883,4716),(10889,363),(10891,10528),(10903,8359),(10909,4000),(10937,2552),(10939,4011),(10949,365),(10957,6209),(10973,4755),(10979,366),(10987,6226),(10993,8428),(11003,4768),(11027,2573),(11047,6260),(11057,2580),(11059,4055),(11069,369),(11071,10702),(11083,8497),(11087,2587),(11093,4807),(11113,8520),(11117,2594),(11119,4077),(11131,10760),(11149,4088),(11159,372),(11161,10789),(11171,7075),(11173,8566),(11177,2608),(11197,6345),(11213,4859),(11239,4121),(11243,4872),(11251,10876),(11257,6379),(11261,7132),(11273,4885),(11279,376),(11287,6396),(11299,4143),(11311,10934),(11317,6413),(11321,7170),(11329,4154),(11351,7189),(11353,8704),(11369,379),(11383,8727),(11393,4937),(11399,380),(11411,7227),(11423,4950),(11437,6481),(11443,8773),(11447,2671),(11467,6498),(11471,7265),(11483,4976),(11489,383),(11491,11108),(11497,6515),(11503,8819),(11519,384),(11527,6532),(11549,385),(11551,11166),(11579,386),(11587,6566),(11593,8888),(11597,2706),(11617,6583),(11621,7360),(11633,5041),(11657,2720),(11677,6617),(11681,7398),(11689,4286),(11699,390),(11701,11311),(11717,2734),(11719,4297),(11731,11340),(11743,9003),(11777,2748),(11779,4319),(11783,5106),(11789,393),(11801,7474),(11807,2755),(11813,5119),(11821,11427),(11827,6702),(11831,7493),(11833,9072),(11839,4341),(11863,9095),(11867,2769),(11887,6736),(11897,2776),(11903,5158),(11909,397),(11923,9141),(11927,2783),(11933,5171),(11939,398),(11941,11543),(11953,9164),(11959,4385),(11969,399),(11971,11572),(11981,7588),(11987,2797),(12007,6804),(12011,7607),(12037,6821),(12041,7626),(12043,9233),(12049,4418),(12071,7645),(12073,9256),(12097,6855),(12101,7664),(12107,2825),(12109,4440),(12113,5249),(12119,404),(12143,5262),(12149,405),(12157,6889),(12161,7702),(12163,9325),(12197,2846),(12203,5288),(12211,11804),(12227,2853),(12239,408),(12241,11833),(12251,7759),(12253,9394),(12263,5314),(12269,409),(12277,6957),(12281,7778),(12289,4506),(12301,11891),(12323,5340),(12329,411),(12343,9463),(12347,2881),(12373,9486),(12377,2888),(12379,4539),(12391,11978),(12401,7854),(12409,4550),(12413,5379),(12421,12007),(12433,9532),(12437,2902),(12451,12036),(12457,7059),(12473,5405),(12479,416),(12487,7076),(12491,7911),(12497,2916),(12503,5418),(12511,12094),(12517,7093),(12527,2923),(12539,418),(12541,12123),(12547,7110),(12553,9624),(12569,419),(12577,7127),(12583,9647),(12589,4616),(12601,12181),(12611,7987),(12613,9670),(12619,4627),(12637,7161),(12641,8006),(12647,2951),(12653,5483),(12659,422),(12671,8025),(12689,423),(12697,7195),(12703,9739),(12713,5509),(12721,12297),(12739,4671),(12743,5522),(12757,7229),(12763,9785),(12781,12355),(12791,8101),(12799,4693),(12809,427),(12821,8120),(12823,9831),(12829,4704),(12841,12413),(12853,9854),(12889,4726),(12893,5587),(12899,430),(12907,7314),(12911,8177),(12917,3014),(12919,4737),(12923,5600),(12941,8196),(12953,5613),(12959,432),(12967,7348),(12973,9946),(12979,4759),(12983,5626),(13001,8234),(13003,9969),(13007,3035),(13009,4770),(13033,9992),(13037,3042),(13043,5652),(13049,435),(13063,10015),(13093,10038),(13099,4803),(13103,5678),(13109,437),(13121,8310),(13127,3063),(13147,7450),(13151,8329),(13159,4825),(13163,5704),(13171,12732),(13177,7467),(13183,10107),(13187,3077),(13217,3084),(13219,4847),(13229,441),(13241,8386),(13249,4858),(13259,442),(13267,7518),(13291,12848),(13297,7535),(13309,4880),(13313,5769),(13327,7552),(13331,8443),(13337,3112),(13339,4891),(13367,3119),(13381,12935),(13397,3126),(13399,4913),(13411,12964),(13417,7603),(13421,8500),(13441,12993)]
def Bs0 : List ℕ := [0, 5, 9, 11, 15, 17, 20, 23, 24, 28, 30]
def Bs1 : List ℕ := [30, 929]
def Bs2 : List ℕ := [929, 1695]
def Bs3 : List ℕ := [1695, 3230, 4689, 6104, 7474, 8826, 10158, 11473, 12785, 14082, 15342, 16615, 17885, 19141, 20389, 21623, 22855, 24086, 25302, 26511, 27741, 28958, 30164, 31364, 32532, 33738, 34900, 36084, 37310, 38453, 39636, 40816, 41993, 43161, 44328, 45483, 46622, 47797, 48962, 50123, 51256, 52381, 53530, 54681, 55832, 56972, 58109, 59262, 60369, 61520, 62656, 63797, 64917, 66056, 67177, 68288, 69417, 70554, 71662, 72782, 73908, 75016, 76119, 77220, 78321, 79462, 80576, 81662, 82758, 83852, 84958, 86083, 87193, 88303, 89387, 90513, 91630, 92734, 93804, 94897, 95966, 97081, 98196, 99286, 100361, 101437, 102523, 103606, 104690, 105802, 106879, 107965, 109037, 110132, 111221, 112301, 113380, 114472, 115573, 116613]
def Bs4 : List ℕ := [116613, 250214, 378700, 504077, 627366, 749022, 869402, 988715, 1107094, 1224705, 1341551, 1457802, 1573496, 1688609]
def Bs5 : List ℕ := [1688609, 1803154, 1917526, 2031235, 2144402, 2257261, 2370175, 2482648, 2594550, 2706231, 2817784, 2928793, 3039851, 3150554, 3260883, 3371104, 3481197, 3591006, 3700586, 3810105, 3919350, 4028441, 4137334, 4246175, 4354604, 4463108, 4571246, 4679153, 4787410, 4895092, 5002691, 5110177, 5217428, 5324859, 5431929, 5539112, 5646076, 5752673, 5859359, 5966033, 6072556, 6179006, 6285420, 6391367, 6497490, 6603185, 6709096, 6814693, 6920384, 7025904, 7131534, 7236925, 7342363, 7447544, 7552535, 7657693, 7762551, 7867347, 7972037, 8077064, 8181714, 8286414, 8390904, 8495137, 8599333, 8703686, 8808007, 8911925, 9016192, 9120086, 9224207, 9327998, 9431873, 9535729, 9639501, 9743138, 9846729, 9950346, 10053898]

set_option maxHeartbeats 100000000 in
theorem main : ∀ x : ℕ, 599 ≤ x → x < 178482302 → (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x)) := by
  have p0 := multi (run0_ok soundB 12) 0 Bs0 10 (fun _ _ => trivial)
    (by intro w hw; interval_cases w <;> decide +kernel) (by decide +kernel)
  have c0 : Cov Rb 0 120 := Cov.congr p0.2 (by decide +kernel) (by decide +kernel)
  have hL11 : ∀ q ∈ L89, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 120 := by decide +kernel
  have hL12 := compl_of_eq (L := L89) (B := 89) (by decide +kernel)
  have hw1 : ∀ w < 1, (runW okB (120 + 30 * 239 * w) 239 8 1 L89 (Bs1.getD w 0) 0 (Bs1.getD w 0)
      (239 / 1) true).1 = true ∧ (runW okB (120 + 30 * 239 * w) 239 8 1 L89 (Bs1.getD w 0) 0
      (Bs1.getD w 0) (239 / 1) true).2 = Bs1.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h01 : Nat.count Nat.Prime 120 = Bs1.getD 0 0 := by
    rw [show (120 : ℕ) = 0 + 12 * 10 by norm_num, p0.1]; decide +kernel
  have p1 := multi (runW_ok soundB (S := 239) (B := 89) (d := 8) (g := 1) (L := L89)
      (by norm_num) (by norm_num)) 120 Bs1 1
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL11 (by omega) hL12 (by omega)⟩)
    hw1 h01
  have c1 : Cov Rb 120 7290 := Cov.congr p1.2 (by decide +kernel) (by decide +kernel)
  have hL21 : ∀ q ∈ L127, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 7290 := by decide +kernel
  have hL22 := compl_of_eq (L := L127) (B := 127) (by decide +kernel)
  have hw2 : ∀ w < 1, (runW okB (7290 + 30 * 239 * w) 239 8 1 L127 (Bs2.getD w 0) 0 (Bs2.getD w 0)
      (239 / 1) true).1 = true ∧ (runW okB (7290 + 30 * 239 * w) 239 8 1 L127 (Bs2.getD w 0) 0
      (Bs2.getD w 0) (239 / 1) true).2 = Bs2.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h02 : Nat.count Nat.Prime 7290 = Bs2.getD 0 0 := by
    rw [show (7290 : ℕ) = 120 + 30 * 239 * 1 by norm_num, p1.1]; decide +kernel
  have p2 := multi (runW_ok soundB (S := 239) (B := 127) (d := 8) (g := 1) (L := L127)
      (by norm_num) (by norm_num)) 7290 Bs2 1
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL21 (by omega) hL22 (by omega)⟩)
    hw2 h02
  have c2 : Cov Rb 7290 14460 := Cov.congr p2.2 (by decide +kernel) (by decide +kernel)
  have hL31 : ∀ q ∈ L1249, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 14460 := by decide +kernel
  have hL32 := compl_of_eq (L := L1249) (B := 1249) (by decide +kernel)
  have hw3 : ∀ w < 99, (runW okB (14460 + 30 * 512 * w) 512 9 8 L1249 (Bs3.getD w 0) 0 (Bs3.getD w 0)
      (512 / 8) true).1 = true ∧ (runW okB (14460 + 30 * 512 * w) 512 9 8 L1249 (Bs3.getD w 0) 0
      (Bs3.getD w 0) (512 / 8) true).2 = Bs3.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h03 : Nat.count Nat.Prime 14460 = Bs3.getD 0 0 := by
    rw [show (14460 : ℕ) = 7290 + 30 * 239 * 1 by norm_num, p2.1]; decide +kernel
  have p3 := multi (runW_ok soundB (S := 512) (B := 1249) (d := 9) (g := 8) (L := L1249)
      (by norm_num) (by norm_num)) 14460 Bs3 99
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL31 (by omega) hL32 (by omega)⟩)
    hw3 h03
  have c3 : Cov Rb 14460 1535100 := Cov.congr p3.2 (by decide +kernel) (by decide +kernel)
  have hL41 : ∀ q ∈ L13441, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 1535100 := by decide +kernel
  have hL42 := compl_of_eq (L := L13441) (B := 13441) (by decide +kernel)
  have hw4 : ∀ w < 13, (runW okB (1535100 + 30 * 65536 * w) 65536 16 1024 L13441 (Bs4.getD w 0) 0 (Bs4.getD w 0)
      (65536 / 1024) true).1 = true ∧ (runW okB (1535100 + 30 * 65536 * w) 65536 16 1024 L13441 (Bs4.getD w 0) 0
      (Bs4.getD w 0) (65536 / 1024) true).2 = Bs4.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h04 : Nat.count Nat.Prime 1535100 = Bs4.getD 0 0 := by
    rw [show (1535100 : ℕ) = 14460 + 30 * 512 * 99 by norm_num, p3.1]; decide +kernel
  have p4 := multi (runW_ok soundB (S := 65536) (B := 13441) (d := 16) (g := 1024) (L := L13441)
      (by norm_num) (by norm_num)) 1535100 Bs4 13
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL41 (by omega) hL42 (by omega)⟩)
    hw4 h04
  have c4 : Cov Rb 1535100 27094140 := Cov.congr p4.2 (by decide +kernel) (by decide +kernel)
  have hL51 : ∀ q ∈ L13441, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 27094140 := by decide +kernel
  have hL52 := compl_of_eq (L := L13441) (B := 13441) (by decide +kernel)
  have hw5 : ∀ w < 78, (runW okB (27094140 + 30 * 65536 * w) 65536 16 16384 L13441 (Bs5.getD w 0) 0 (Bs5.getD w 0)
      (65536 / 16384) true).1 = true ∧ (runW okB (27094140 + 30 * 65536 * w) 65536 16 16384 L13441 (Bs5.getD w 0) 0
      (Bs5.getD w 0) (65536 / 16384) true).2 = Bs5.getD (w + 1) 0 := by
    intro w hw; interval_cases w <;> decide +kernel
  have h05 : Nat.count Nat.Prime 27094140 = Bs5.getD 0 0 := by
    rw [show (27094140 : ℕ) = 1535100 + 30 * 65536 * 13 by norm_num, p4.1]; decide +kernel
  have p5 := multi (runW_ok soundB (S := 65536) (B := 13441) (d := 16) (g := 16384) (L := L13441)
      (by norm_num) (by norm_num)) 27094140 Bs5 78
    (by intro w hw; exact ⟨by omega, by omega, dataOK_of hL51 (by omega) hL52 (by omega)⟩)
    hw5 h05
  have c5 : Cov Rb 27094140 180448380 := Cov.congr p5.2 (by decide +kernel) (by decide +kernel)
  intro n h1 h2
  exact (c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5)))))) n (by omega) (by omega) h1 h2

end OMA.Q1B

theorem oeis_a366274_R1_H2_R1_H2_case2Proof : OMA.R_oeis_a366274_R1_H2_R1_H2_R1.H2 := by
  intro x _ h1 h2
  exact OMA.Q1B.main x h1 h2

end OMACombCase2


theorem OMA.solution : OMA.R_oeis_a366274_R1_H2_R1.H2 :=
  OMA.R_oeis_a366274_R1_H2_R1_H2_R1.main OMACombCase1.oeis_a366274_R1_H2_R1_H2_case1Proof OMACombCase2.oeis_a366274_R1_H2_R1_H2_case2Proof
