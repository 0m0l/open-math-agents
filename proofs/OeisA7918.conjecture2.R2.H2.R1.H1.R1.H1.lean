import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1
import Mathlib

/-! Finite slice of Dusart's explicit bound: |θ(x) - x| ≤ x / log³ x for 9·10^7 ≤ x < 10^8.
Kernel-evaluated wheel-30 sieve (sound and complete) with SWAR popcounts (reused from the finite
prime-counting leaves of the same problems), weighted popcounts giving the sum
of the primes in each block, blockwise chord/tangent bounds for the sum of log p, and logarithm
certificates 2 ^ e ≤ t ^ 131072 < 2 ^ (e + 1). -/

namespace OMA.Q34


/-! ### Geometric bit patterns -/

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

/-! ### Marks of one sieving prime in a residue class segment -/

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

/-! ### Arithmetic of the first index -/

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

/-! ### Exactness of the class sieve -/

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

/-! ### SWAR popcount -/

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

/-! ### Trial division -/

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


/-! ### Weighted popcount -/

/-- bit `i` is set iff `i < 2 ^ d` and bit `j` of `i` is set -/
def msk : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, j => msk d j ||| ((if j = d then 2 ^ 2 ^ d - 1 else msk d j) <<< 2 ^ d)

lemma testBit_msk (d j : ℕ) : ∀ i, (msk d j).testBit i = decide (i < 2 ^ d ∧ i.testBit j = true) := by
  induction d with
  | zero => intro i; simp only [msk, Nat.zero_testBit, pow_zero]; by_cases h : i = 0 <;> simp [h]
  | succ d ih =>
    intro i
    simp only [msk, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    by_cases hi : i < 2 ^ d
    · have : ¬ (2 ^ d ≤ i) := by omega
      have h2 : i < 2 ^ (d + 1) := by rw [pow_succ]; omega
      simp [hi, this, h2]
    · have hle : 2 ^ d ≤ i := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hd : (2 ^ d + m).testBit d = !m.testBit d := Nat.testBit_two_pow_add_eq m d
      by_cases hm : m < 2 ^ d
      · have hmd : m.testBit d = false := Nat.testBit_eq_false_of_lt hm
        have h2 : 2 ^ d + m < 2 ^ (d + 1) := by rw [pow_succ]; omega
        split_ifs with hj
        · subst hj
          simp [hi, hd, hmd, h2, Nat.testBit_two_pow_sub_one, hm]
        · have hj' : (2 ^ d + m).testBit j = m.testBit j := by
            rcases Nat.lt_or_gt_of_ne hj with h | h
            · exact Nat.testBit_two_pow_add_gt h m
            · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) h.le)),
                Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h))]
          simp [hi, h2, hm, hj', ih]
      · have h2 : ¬ (2 ^ d + m < 2 ^ (d + 1)) := by rw [pow_succ]; omega
        split_ifs with hj
        · simp [hi, h2, Nat.testBit_two_pow_sub_one, hm]
        · simp [hi, h2, ih, hm]

/-- binary expansion -/
lemma bin_exp : ∀ d i : ℕ, i < 2 ^ d → i = ∑ j ∈ Finset.range d, 2 ^ j * (if i.testBit j then 1 else 0) := by
  intro d
  induction d with
  | zero => intro i hi; simp at hi; simp [hi]
  | succ d ih =>
    intro i hi
    rw [Finset.sum_range_succ']
    have h2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have e1 := ih (i / 2) h2
    have e2 : ∑ j ∈ Finset.range d, 2 ^ (j + 1) * (if i.testBit (j + 1) then 1 else 0) =
        2 * ∑ j ∈ Finset.range d, 2 ^ j * (if (i / 2).testBit j then 1 else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [Nat.testBit_div_two, pow_succ]; ring
    rw [e2, ← e1, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

/-- weighted bit sum -/
def ws (y n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if y.testBit i then i else 0

def wpcA (d y : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => wpcA d y j + 2 ^ j * pcnt d (y &&& msk d j)

lemma wpcA_eq (d y : ℕ) : ∀ m, wpcA d y m = ∑ j ∈ Finset.range m, 2 ^ j *
    ∑ i ∈ Finset.range (2 ^ d), (if y.testBit i ∧ i.testBit j then 1 else 0) := by
  intro m
  induction m with
  | zero => simp [wpcA]
  | succ m ih =>
    rw [wpcA, ih, Finset.sum_range_succ, pcnt_eq, Nat.count_eq_card_filter_range, Finset.card_filter]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [Nat.testBit_and, testBit_msk, hi]

lemma wpc_eq (d y : ℕ) : wpcA d y d = ws y (2 ^ d) := by
  rw [wpcA_eq, ws]
  have : ∀ i ∈ Finset.range (2 ^ d), (if y.testBit i then i else 0) =
      ∑ j ∈ Finset.range d, 2 ^ j * (if y.testBit i ∧ i.testBit j then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hy : y.testBit i
    · simp only [hy, if_true, true_and]; exact bin_exp d i hi
    · simp [hy]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]

lemma ws_mod_two_pow {k n : ℕ} (hk : k ≤ n) (y : ℕ) : ws (y % 2 ^ k) n = ws y k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [ws, Finset.sum_range_add, ws]
  have h0 : ∑ x ∈ Finset.range m, (if (y % 2 ^ k).testBit (k + x) = true then k + x else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp [Nat.testBit_mod_two_pow]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

/-! ### Prime sums over ranges and residue classes -/

/-- `∑_{a ≤ m < a + n, m prime} f m` -/
def PSum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a n : ℕ) : M :=
  ∑ j ∈ Finset.range n, if (a + j).Prime then f (a + j) else 0

lemma PSum_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a m n : ℕ) :
    PSum f a (m + n) = PSum f a m + PSum f (a + m) n := by
  unfold PSum; rw [Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; rw [add_assoc]

/-- class sum `∑_{i < k, a + 30 i prime} f (a + 30 i)` -/
def CS {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a k : ℕ) : M :=
  ∑ i ∈ Finset.range k, if (a + 30 * i).Prime then f (a + 30 * i) else 0

lemma cls30S {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b m : ℕ) :
    PSum f b (30 * m) = ∑ r ∈ Finset.range 30, CS f (b + r) m := by
  induction m with
  | zero => simp [PSum, CS]
  | succ m ih =>
    rw [show 30 * (m + 1) = 30 * m + 30 by ring, PSum_add, ih]
    simp only [CS, Finset.sum_range_succ (n := m), Finset.sum_add_distrib]
    congr 1
    unfold PSum
    apply Finset.sum_congr rfl; intro r _
    rw [show b + 30 * m + r = b + r + 30 * m by ring]

lemma zcS {M : Type*} [AddCommMonoid M] (f : ℕ → M) {b d r : ℕ} (hd : 1 < d) (hdb : d ∣ b) (hdr : d ∣ r)
    (hd30 : d ∣ 30) (hd5 : d ≤ 5) (h30 : 30 ≤ b) (m : ℕ) : CS f (b + r) m = 0 := by
  apply Finset.sum_eq_zero; intro i _
  have : ¬ (b + r + 30 * i).Prime := by
    intro hp
    have hdd : d ∣ b + r + 30 * i := dvd_add (dvd_add hdb hdr) (dvd_mul_of_dvd_left hd30 _)
    rcases hp.eq_one_or_self_of_dvd _ hdd with h | h <;> omega
  simp [this]

lemma PSum_classes {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b m : ℕ) (hb : 30 ∣ b) (h : 30 ≤ b) :
    PSum f b (30 * m) = CS f (b + 1) m + CS f (b + 7) m + CS f (b + 11) m + CS f (b + 13) m +
      CS f (b + 17) m + CS f (b + 19) m + CS f (b + 23) m + CS f (b + 29) m := by
  rw [cls30S]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have z2 : ∀ r, 2 ∣ r → CS f (b + r) m = 0 := fun r hr =>
    zcS f (d := 2) (by norm_num) (dvd_trans (by norm_num) hb) hr (by norm_num) (by norm_num) h m
  have z3 : ∀ r, 3 ∣ r → CS f (b + r) m = 0 := fun r hr =>
    zcS f (d := 3) (by norm_num) (dvd_trans (by norm_num) hb) hr (by norm_num) (by norm_num) h m
  have z5 : ∀ r, 5 ∣ r → CS f (b + r) m = 0 := fun r hr =>
    zcS f (d := 5) (by norm_num) (dvd_trans (by norm_num) hb) hr (by norm_num) (by norm_num) h m
  rw [z2 0 (by norm_num), z2 2 (by norm_num), z3 3 (by norm_num), z2 4 (by norm_num), z5 5 (by norm_num),
    z2 6 (by norm_num), z2 8 (by norm_num), z3 9 (by norm_num), z2 10 (by norm_num), z2 12 (by norm_num),
    z2 14 (by norm_num), z3 15 (by norm_num), z2 16 (by norm_num), z2 18 (by norm_num), z2 20 (by norm_num),
    z3 21 (by norm_num), z2 22 (by norm_num), z2 24 (by norm_num), z5 25 (by norm_num), z2 26 (by norm_num),
    z3 27 (by norm_num), z2 28 (by norm_num)]
  simp only [add_zero, zero_add]

/-- class bitmap of primes -/
def bmp (N S : ℕ) (L : List (ℕ × ℕ)) (r : ℕ) : ℕ := (2 ^ S - 1) ^^^ sv (N + r) S L 0

lemma CS_one_eq {a S B d k : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    CS (fun _ => (1 : ℕ)) a k = pcnt d (((2 ^ S - 1) ^^^ sv a S L 0) % 2 ^ k) := by
  rw [← G_eq_pcnt hL hC hB ha h2a hkS hkd, G, Nat.count_eq_card_filter_range, Finset.card_filter, CS]

lemma CS_id_eq {a S B d k : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < a)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : a + 30 * S ≤ (B + 1) * (B + 1)) (ha : Nat.Coprime a 30) (h2a : 2 ≤ a)
    (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    CS (fun m => m) a k = a * pcnt d (((2 ^ S - 1) ^^^ sv a S L 0) % 2 ^ k) +
      30 * wpcA d (((2 ^ S - 1) ^^^ sv a S L 0) % 2 ^ k) d := by
  rw [← CS_one_eq hL hC hB ha h2a hkS hkd, wpc_eq, ws_mod_two_pow hkd, CS, CS, ws, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hs := sieve_iff hL hC hB ha h2a (by omega : i < S)
  by_cases hp : (a + 30 * i).Prime
  · have h1 := hs.mp hp
    simp [hp, h1, (by omega : i < S)]
  · have h1 : (sv a S L 0).testBit i = true := by
      by_contra h; exact hp (hs.mpr (by simpa using h))
    simp [hp, h1]; omega

/-- primes in `[N, N + 30 k)` -/
def cnt8 (N S d : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  pcnt d (bmp N S L 1 % 2 ^ k) + pcnt d (bmp N S L 7 % 2 ^ k) + pcnt d (bmp N S L 11 % 2 ^ k) +
  pcnt d (bmp N S L 13 % 2 ^ k) + pcnt d (bmp N S L 17 % 2 ^ k) + pcnt d (bmp N S L 19 % 2 ^ k) +
  pcnt d (bmp N S L 23 % 2 ^ k) + pcnt d (bmp N S L 29 % 2 ^ k)

def sm1 (N S d : ℕ) (L : List (ℕ × ℕ)) (k r : ℕ) : ℕ :=
  (N + r) * pcnt d (bmp N S L r % 2 ^ k) + 30 * wpcA d (bmp N S L r % 2 ^ k) d

/-- sum of the primes in `[N, N + 30 k)` -/
def sum8 (N S d : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  sm1 N S d L k 1 + sm1 N S d L k 7 + sm1 N S d L k 11 + sm1 N S d L k 13 + sm1 N S d L k 17 +
  sm1 N S d L k 19 + sm1 N S d L k 23 + sm1 N S d L k 29

/-- hypotheses on the sieving data -/
def DataOK (N S B : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N) ∧
    (∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L) ∧ N + 30 + 30 * S ≤ (B + 1) * (B + 1)

lemma win_cs {N S B d k : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N) (hD : DataOK N S B L)
    (hkS : k ≤ S) (hkd : k ≤ 2 ^ d) :
    PSum (fun _ => (1 : ℕ)) N (30 * k) = cnt8 N S d L k ∧ PSum (fun m => m) N (30 * k) = sum8 N S d L k := by
  obtain ⟨hL, hC, hB⟩ := hD
  rw [PSum_classes _ N k hN h30, PSum_classes _ N k hN h30]
  obtain ⟨t, rfl⟩ := hN
  have key : ∀ r, r < 30 → Nat.Coprime r 30 →
      CS (fun _ => (1 : ℕ)) (30 * t + r) k = pcnt d (bmp (30 * t) S L r % 2 ^ k) ∧
      CS (fun m => m) (30 * t + r) k = sm1 (30 * t) S d L k r := by
    intro r hr hcop
    have hL' : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 30 * t + r := by
      intro q hq; have := hL q hq; omega
    have hco : Nat.Coprime (30 * t + r) 30 := by
      rw [show 30 * t + r = r + t * 30 by ring]
      exact (Nat.coprime_add_mul_right_left r 30 t).mpr hcop
    exact ⟨CS_one_eq hL' hC (by omega) hco (by omega) hkS hkd,
      CS_id_eq hL' hC (by omega) hco (by omega) hkS hkd⟩
  obtain ⟨a1, b1⟩ := key 1 (by norm_num) (by norm_num)
  obtain ⟨a7, b7⟩ := key 7 (by norm_num) (by norm_num)
  obtain ⟨a11, b11⟩ := key 11 (by norm_num) (by norm_num)
  obtain ⟨a13, b13⟩ := key 13 (by norm_num) (by norm_num)
  obtain ⟨a17, b17⟩ := key 17 (by norm_num) (by norm_num)
  obtain ⟨a19, b19⟩ := key 19 (by norm_num) (by norm_num)
  obtain ⟨a23, b23⟩ := key 23 (by norm_num) (by norm_num)
  obtain ⟨a29, b29⟩ := key 29 (by norm_num) (by norm_num)
  rw [a1, a7, a11, a13, a17, a19, a23, a29, b1, b7, b11, b13, b17, b19, b23, b29]
  exact ⟨rfl, rfl⟩

lemma dataOK_of {N0 N S B : ℕ} {L : List (ℕ × ℕ)}
    (h1 : ∀ q ∈ L, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < N0) (hN : N0 ≤ N)
    (hC : ∀ q, q.Prime → 7 ≤ q → q ≤ B → ∃ u, (q, u) ∈ L)
    (hB : N + 30 + 30 * S ≤ (B + 1) * (B + 1)) : DataOK N S B L :=
  ⟨fun q hq => by have := h1 q hq; omega, hC, hB⟩


/-! ### Chebyshev's function through prime sums -/

noncomputable def Th (t : ℕ) : ℝ := PSum (fun m : ℕ => Real.log m) 0 t

lemma Th_add (t n : ℕ) : Th (t + n) = Th t + PSum (fun m : ℕ => Real.log m) t n := by
  unfold Th; rw [PSum_add, zero_add]

lemma PSum_log_nonneg (a n : ℕ) : 0 ≤ PSum (fun m : ℕ => Real.log m) a n := by
  apply Finset.sum_nonneg; intro j _
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_refl 0

lemma Th_mono {a b : ℕ} (h : a ≤ b) : Th a ≤ Th b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Th_add]; linarith [PSum_log_nonneg a n]

lemma theta_eq_Th (n : ℕ) : Chebyshev.theta n = Th (n + 1) := by
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter, Th, PSum]
  simp only [zero_add]
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_Ioc] at hj; simp only [Finset.mem_range]; omega
  · intro j hj hj'
    simp only [Finset.mem_Ioc, not_and, not_le] at hj'
    simp only [Finset.mem_range] at hj
    have : j = 0 := by by_contra h; have := hj' (by omega); omega
    subst this; simp [Nat.not_prime_zero]

/-! ### Logarithm certificates -/

def qq : ℕ := 131072

def lc (t e : ℕ) : Bool := Nat.ble (2 ^ e) (t ^ qq) && Nat.blt (t ^ qq) (2 ^ (e + 1))

lemma lc_spec {t e : ℕ} (h : lc t e = true) (ht : 0 < t) :
    (e : ℝ) * Real.log 2 ≤ qq * Real.log t ∧ (qq : ℝ) * Real.log t < (e + 1) * Real.log 2 := by
  simp only [lc, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have h1 : ((2 : ℝ) ^ e) ≤ (t : ℝ) ^ qq := by exact_mod_cast h.1
  have h2 : (t : ℝ) ^ qq < (2 : ℝ) ^ (e + 1) := by exact_mod_cast h.2
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  constructor
  · have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at this
  · have := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith

/-! ### Block estimates -/

lemma cast_PSum_one (a n : ℕ) : ((PSum (fun _ => (1 : ℕ)) a n : ℕ) : ℝ) =
    ∑ j ∈ Finset.range n, if (a + j).Prime then (1 : ℝ) else 0 := by
  simp [PSum, Nat.cast_sum, Nat.cast_ite]

lemma cast_PSum_id (a n : ℕ) : ((PSum (fun m => m) a n : ℕ) : ℝ) =
    ∑ j ∈ Finset.range n, if (a + j).Prime then ((a : ℝ) + j) else 0 := by
  simp [PSum, Nat.cast_sum, Nat.cast_ite]

lemma PSum_id_bounds (a n : ℕ) :
    PSum (fun _ => (1 : ℕ)) a n * a ≤ PSum (fun m => m) a n ∧
    PSum (fun m => m) a n ≤ PSum (fun _ => (1 : ℕ)) a n * (a + n) := by
  unfold PSum
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
  · apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj; split_ifs <;> simp <;> omega

lemma chord_pt {a n j : ℝ} (ha : 0 < a) (hj : 0 ≤ j) (hjn : j ≤ n) (hn : 0 < n) :
    (n - j) * Real.log a + j * Real.log (a + n) ≤ n * Real.log (a + j) := by
  have hc := (strictConcaveOn_log_Ioi).concaveOn.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (show 0 < a + n by linarith)) (div_nonneg (sub_nonneg.mpr hjn) hn.le)
    (div_nonneg hj hn.le) (by field_simp; ring : (n - j) / n + j / n = 1)
  simp only [smul_eq_mul] at hc
  have e : (n - j) / n * a + j / n * (a + n) = a + j := by field_simp; ring
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hn.le
  have e2 : n * ((n - j) / n * Real.log a + j / n * Real.log (a + n)) =
      (n - j) * Real.log a + j * Real.log (a + n) := by field_simp
  linarith

/-- chord (lower) bound -/
lemma block_chord (a n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    ((PSum (fun _ => (1 : ℕ)) a n * (a + n) - PSum (fun m => m) a n : ℕ) : ℝ) * Real.log a +
      ((PSum (fun m => m) a n - PSum (fun _ => (1 : ℕ)) a n * a : ℕ) : ℝ) * Real.log (a + n : ℕ) ≤
      n * PSum (fun m : ℕ => Real.log m) a n := by
  obtain ⟨h1, h2⟩ := PSum_id_bounds a n
  rw [Nat.cast_sub h2, Nat.cast_sub h1]
  push_cast
  rw [cast_PSum_one, cast_PSum_id]
  have e : (((∑ j ∈ Finset.range n, if (a + j).Prime then (1 : ℝ) else 0) * ((a : ℝ) + n) -
      ∑ j ∈ Finset.range n, if (a + j).Prime then ((a : ℝ) + j) else 0) * Real.log a +
      ((∑ j ∈ Finset.range n, if (a + j).Prime then ((a : ℝ) + j) else 0) -
        (∑ j ∈ Finset.range n, if (a + j).Prime then (1 : ℝ) else 0) * a) * Real.log (a + n)) =
      ∑ j ∈ Finset.range n, if (a + j).Prime then
        (((n : ℝ) - j) * Real.log a + j * Real.log (a + n)) else 0 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  rw [e]; unfold PSum; rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
  split_ifs
  · have := chord_pt (a := (a : ℝ)) (n := (n : ℝ)) (j := (j : ℝ)) (by exact_mod_cast ha) (by positivity)
      (by exact_mod_cast hj.le) (by exact_mod_cast hn)
    push_cast; exact this
  · simp

/-- tangent (upper) bound -/
lemma block_tangent (a n : ℕ) (ha : 0 < a) :
    a * PSum (fun m : ℕ => Real.log m) a n ≤
      (PSum (fun _ => (1 : ℕ)) a n : ℕ) * a * Real.log a +
      ((PSum (fun m => m) a n - PSum (fun _ => (1 : ℕ)) a n * a : ℕ) : ℝ) := by
  obtain ⟨h1, _⟩ := PSum_id_bounds a n
  rw [Nat.cast_sub h1]
  push_cast
  rw [cast_PSum_one, cast_PSum_id]
  have e : (∑ j ∈ Finset.range n, if (a + j).Prime then (1 : ℝ) else 0) * a * Real.log a +
      ((∑ j ∈ Finset.range n, if (a + j).Prime then ((a : ℝ) + j) else 0) -
        (∑ j ∈ Finset.range n, if (a + j).Prime then (1 : ℝ) else 0) * a) =
      ∑ j ∈ Finset.range n, if (a + j).Prime then ((a : ℝ) * Real.log a + j) else 0 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  rw [e]; unfold PSum; rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  split_ifs
  · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hl := Real.log_le_sub_one_of_pos (x := ((a : ℝ) + j) / a) (by positivity)
    rw [Real.log_div (by positivity) ha'.ne'] at hl
    have e : ((a : ℝ) + j) / a - 1 = j / a := by field_simp; ring
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hl ha'.le
    have e2 : (a : ℝ) * (j / a) = j := by field_simp
    push_cast
    nlinarith
  · simp

lemma block_first (a n : ℕ) (ha : 0 < a) :
    (PSum (fun _ => (1 : ℕ)) a n : ℕ) * Real.log a ≤ PSum (fun m : ℕ => Real.log m) a n ∧
    PSum (fun m : ℕ => Real.log m) a n ≤ (PSum (fun _ => (1 : ℕ)) a n : ℕ) * Real.log (a + n : ℕ) := by
  rw [cast_PSum_one]; unfold PSum
  rw [Finset.sum_mul, Finset.sum_mul]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  constructor
  · apply Finset.sum_le_sum; intro j _
    split_ifs
    · rw [one_mul]; exact Real.log_le_log ha' (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    · simp
  · apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
    split_ifs
    · rw [one_mul]; exact Real.log_le_log (by push_cast; positivity) (by exact_mod_cast (by omega : a + j ≤ a + n))
    · simp

/-! ### Certified states and steps -/

/-- `lo · log 2 ≤ qq · Θ(t) ≤ uA · log 2 + qq · uR` -/
def Inv (t : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  (st.1 : ℝ) * Real.log 2 ≤ qq * Th t ∧ (qq : ℝ) * Th t ≤ st.2.1 * Real.log 2 + qq * st.2.2

def stepC (a b ea eb c s : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 + ((c * b - s) * ea + (s - c * a) * eb) / (b - a), st.2.1 + c * (ea + 1),
    st.2.2 + (s - c * a + a - 1) / a)

def stepR (a b ea eb c : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 + c * ea, st.2.1 + c * (eb + 1), st.2.2)

lemma ceil_le' {X a : ℕ} (ha : 0 < a) : X ≤ (X + a - 1) / a * a := by
  have := Nat.lt_div_mul_add (a := X + a - 1) ha
  omega

lemma qq_pos : (0 : ℝ) < qq := by norm_num [qq]

lemma stepC_ok {a b n ea eb c s : ℕ} {st : ℕ × ℕ × ℕ} (ha : 0 < a) (hn : 0 < n) (hb : b = a + n)
    (hc : c = PSum (fun _ => (1 : ℕ)) a n) (hs : s = PSum (fun m => m) a n)
    (hI : Inv a st) (hea : lc a ea = true) (heb : lc b eb = true) :
    Inv b (stepC a b ea eb c s st) := by
  subst hb hc hs
  obtain ⟨la1, la2⟩ := lc_spec hea ha
  obtain ⟨lb1, _⟩ := lc_spec heb (by omega)
  have hch := block_chord a n ha hn
  have htg := block_tangent a n ha
  set c := PSum (fun _ => (1 : ℕ)) a n
  set s := PSum (fun m => m) a n
  set P := PSum (fun m : ℕ => Real.log m) a n
  set X := c * (a + n) - s
  set Y := s - c * a
  have hq := qq_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTh : Th (a + n) = Th a + P := Th_add a n
  obtain ⟨I1, I2⟩ := hI
  simp only [Inv, stepC, Nat.add_sub_cancel_left]
  rw [hTh]
  push_cast
  set Δ := (X * ea + Y * eb) / n
  have hΔ : Δ * n ≤ X * ea + Y * eb := Nat.div_mul_le_self _ _
  have hΔR : (Δ : ℝ) * n ≤ X * ea + Y * eb := by exact_mod_cast hΔ
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have k1 : (X : ℝ) * (ea * Real.log 2) ≤ X * (qq * Real.log a) := mul_le_mul_of_nonneg_left la1 hX
    have k2 : (Y : ℝ) * (eb * Real.log 2) ≤ Y * (qq * Real.log (a + n : ℕ)) :=
      mul_le_mul_of_nonneg_left lb1 hY
    have k3 : (n : ℝ) * (Δ * Real.log 2) ≤ n * (qq * P) := by
      have := mul_le_mul_of_nonneg_right hΔR hl2.le
      have h4 := mul_le_mul_of_nonneg_left hch hq.le
      nlinarith
    have k4 := le_of_mul_le_mul_left k3 hn'
    nlinarith
  · have k1 : (qq : ℝ) * (a * P) ≤ qq * (c * a * Real.log a + Y) := mul_le_mul_of_nonneg_left htg hq.le
    have k2 : (c : ℝ) * a * (qq * Real.log a) ≤ c * a * ((ea + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left la2.le (by positivity)
    have k3 : (Y : ℝ) ≤ ((Y + a - 1) / a : ℕ) * a := by exact_mod_cast ceil_le' (X := Y) ha
    have k5 : (a : ℝ) * (qq * P) ≤ a * (c * ((ea + 1) * Real.log 2) + qq * ((Y + a - 1) / a : ℕ)) := by
      nlinarith
    have k6 := le_of_mul_le_mul_left k5 ha'
    nlinarith

lemma stepR_ok {a b n ea eb c : ℕ} {st : ℕ × ℕ × ℕ} (ha : 0 < a) (hb : b = a + n)
    (hc : c = PSum (fun _ => (1 : ℕ)) a n)
    (hI : Inv a st) (hea : lc a ea = true) (heb : lc b eb = true) :
    Inv b (stepR a b ea eb c st) := by
  subst hb hc
  obtain ⟨la1, _⟩ := lc_spec hea ha
  obtain ⟨_, lb2⟩ := lc_spec heb (by omega)
  obtain ⟨f1, f2⟩ := block_first a n ha
  set c := PSum (fun _ => (1 : ℕ)) a n
  set P := PSum (fun m : ℕ => Real.log m) a n
  have hq := qq_pos
  have hTh : Th (a + n) = Th a + P := Th_add a n
  obtain ⟨I1, I2⟩ := hI
  simp only [Inv, stepR]
  rw [hTh]
  push_cast
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  constructor
  · have k1 : (c : ℝ) * (ea * Real.log 2) ≤ c * (qq * Real.log a) := mul_le_mul_of_nonneg_left la1 hc0
    have k2 := mul_le_mul_of_nonneg_left f1 hq.le
    nlinarith
  · have k1 : (c : ℝ) * (qq * Real.log (a + n : ℕ)) ≤ c * ((eb + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left lb2.le hc0
    have k2 := mul_le_mul_of_nonneg_left f2 hq.le
    nlinarith

/-! ### The tolerance check -/

def T10 : ℕ := 10000000000

def chk (a b eb lo uA uR : ℕ) : Bool :=
  decide (3 ≤ a) &&
  Nat.ble ((b * qq * T10 - lo * 6931471803) * ((eb + 1) * 6931471808) ^ 3) (a * qq ^ 4 * T10 ^ 4) &&
  Nat.ble ((uA * 6931471808 + qq * T10 * uR - a * qq * T10) * ((eb + 1) * 6931471808) ^ 3)
    (a * qq ^ 4 * T10 ^ 4)

def CovR (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x < b → |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

lemma CovR.refl (a : ℕ) : CovR a a := fun x h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

lemma CovR.trans {a b c : ℕ} (h1 : CovR a b) (h2 : CovR b c) : CovR a c := by
  intro x hx1 hx2
  rcases lt_or_ge x b with h | h
  · exact h1 x hx1 h
  · exact h2 x h hx2

lemma cast_tsub_ge (A B : ℕ) : (A : ℝ) - B ≤ ((A - B : ℕ) : ℝ) := by
  rcases le_total B A with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

lemma tol_aux {Y W a K : ℝ} {Z : ℝ} (hK : 0 < K) (hW : 0 < W) (hY : Y * K ≤ Z)
    (hZ : Z * (W * K ^ 3) ≤ a * K ^ 4) : Y ≤ a / W := by
  rw [le_div_iff₀ hW]
  have h1 : Y * K * (W * K ^ 3) ≤ Z * (W * K ^ 3) := mul_le_mul_of_nonneg_right hY (by positivity)
  have h2 : Y * W * K ^ 4 ≤ a * K ^ 4 := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

lemma chk_ok {a b eb lo uA uR : ℕ} (h : chk a b eb lo uA uR = true) (heb : lc b eb = true)
    (hlo : (lo : ℝ) * Real.log 2 ≤ qq * Th a) (hup : (qq : ℝ) * Th b ≤ uA * Real.log 2 + qq * uR) :
    CovR a b := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨h3, hi⟩, hii⟩ := h
  intro x hax hxb
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg a) hax
  have hab : a < b := by exact_mod_cast lt_of_le_of_lt hax hxb
  set n := ⌊x⌋₊ with hn
  have han : a ≤ n := Nat.le_floor hax
  have hnb : n < b := (Nat.floor_lt hx0).mpr hxb
  have hθ : Chebyshev.theta x = Th (n + 1) := by
    rw [Chebyshev.theta_eq_theta_coe_floor, ← hn, theta_eq_Th]
  have hT1 : Th a ≤ Th (n + 1) := Th_mono (by omega)
  have hT2 : Th (n + 1) ≤ Th b := Th_mono (by omega)
  have hq := qq_pos
  have l2a : (6931471803 : ℝ) < T10 * Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [T10] at this ⊢; linarith
  have l2b : (T10 : ℝ) * Real.log 2 < 6931471808 := by
    have := Real.log_two_lt_d9; norm_num [T10] at this ⊢; linarith
  have hT : (0 : ℝ) < T10 := by norm_num [T10]
  set K : ℝ := qq * T10 with hK
  have hK0 : 0 < K := by positivity
  set U : ℝ := ((eb : ℝ) + 1) * 6931471808 / K with hU
  have hU0 : 0 < U := by positivity
  set W := U ^ 3 with hW
  have hW0 : 0 < W := by positivity
  have hx3 : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast h3) hax
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLb : Real.log x ≤ U := by
    obtain ⟨_, lb2⟩ := lc_spec heb (by omega)
    have e1 : Real.log x ≤ Real.log b := Real.log_le_log (by linarith) hxb.le
    rw [hU, le_div_iff₀ hK0, hK]
    have : (qq : ℝ) * Real.log b * T10 ≤ (eb + 1) * (T10 * Real.log 2) := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) eb]
  have hL3 : Real.log x ^ 3 ≤ W := pow_le_pow_left₀ hL0.le hLb 3
  have hfin : (a : ℝ) / W ≤ x / Real.log x ^ 3 :=
    div_le_div₀ hx0 hax (by positivity) hL3
  have hV : ((((eb + 1) * 6931471808) ^ 3 : ℕ) : ℝ) = W * K ^ 3 := by
    rw [hW, hU]; push_cast; field_simp
  have hM : ((a * qq ^ 4 * T10 ^ 4 : ℕ) : ℝ) = a * K ^ 4 := by rw [hK]; push_cast; ring
  rw [abs_le]
  constructor
  · have hY : ((b : ℝ) - Th a) * K ≤ (((b * qq * T10 - lo * 6931471803 : ℕ)) : ℝ) := by
      refine le_trans ?_ (cast_tsub_ge _ _)
      push_cast
      rw [hK]
      have : (lo : ℝ) * 6931471803 ≤ lo * (T10 * Real.log 2) :=
        mul_le_mul_of_nonneg_left l2a.le (Nat.cast_nonneg _)
      nlinarith
    have hZ : (((b * qq * T10 - lo * 6931471803 : ℕ)) : ℝ) * (W * K ^ 3) ≤ a * K ^ 4 := by
      rw [← hV, ← hM]; exact_mod_cast hi
    have := tol_aux hK0 hW0 hY hZ
    rw [hθ]; linarith
  · have hY : (Th b - a) * K ≤ (((uA * 6931471808 + qq * T10 * uR - a * qq * T10 : ℕ)) : ℝ) := by
      refine le_trans ?_ (cast_tsub_ge _ _)
      push_cast
      rw [hK]
      have : (uA : ℝ) * (T10 * Real.log 2) ≤ uA * 6931471808 :=
        mul_le_mul_of_nonneg_left l2b.le (Nat.cast_nonneg _)
      nlinarith
    have hZ : (((uA * 6931471808 + qq * T10 * uR - a * qq * T10 : ℕ)) : ℝ) * (W * K ^ 3) ≤ a * K ^ 4 := by
      rw [← hV, ← hM]; exact_mod_cast hii
    have := tol_aux hK0 hW0 hY hZ
    rw [hθ]; linarith

/-! ### Runners -/

def runC (N S d : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ → Bool × ℕ × (ℕ × ℕ × ℕ)
  | k, _, [], st => (true, k, st)
  | k, e, p :: rest, st =>
    if k < p.1 ∧ p.1 ≤ S ∧ lc (N + 30 * p.1) p.2 = true then
      runC N S d L p.1 p.2 rest (stepC (N + 30 * k) (N + 30 * p.1) e p.2
        (cnt8 N S d L p.1 - cnt8 N S d L k) (sum8 N S d L p.1 - sum8 N S d L k) st)
    else (false, k, st)

def runR (N S d : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ → Bool × ℕ × (ℕ × ℕ × ℕ)
  | k, _, [], st => (true, k, st)
  | k, e, p :: rest, st =>
    if k < p.1 ∧ p.1 ≤ S ∧ lc (N + 30 * p.1) p.2 = true ∧
        chk (N + 30 * k) (N + 30 * p.1) p.2 st.1
          (st.2.1 + (cnt8 N S d L p.1 - cnt8 N S d L k) * (p.2 + 1)) st.2.2 = true then
      runR N S d L p.1 p.2 rest (stepR (N + 30 * k) (N + 30 * p.1) e p.2
        (cnt8 N S d L p.1 - cnt8 N S d L k) st)
    else (false, k, st)

lemma blk_eq {N S B d k k' : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N) (hD : DataOK N S B L)
    (hSd : S ≤ 2 ^ d) (hk : k ≤ k') (hk' : k' ≤ S) :
    cnt8 N S d L k' - cnt8 N S d L k = PSum (fun _ => (1 : ℕ)) (N + 30 * k) (30 * (k' - k)) ∧
    sum8 N S d L k' - sum8 N S d L k = PSum (fun m => m) (N + 30 * k) (30 * (k' - k)) := by
  obtain ⟨c1, s1⟩ := win_cs (d := d) hN h30 hD hk' (hk'.trans hSd)
  obtain ⟨c0, s0⟩ := win_cs (d := d) hN h30 hD (hk.trans hk') ((hk.trans hk').trans hSd)
  have e : 30 * k' = 30 * k + 30 * (k' - k) := by omega
  rw [e, PSum_add] at c1 s1
  rw [← c1, ← s1, ← c0, ← s0]
  omega

theorem runC_spec {N S B d : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N) (hD : DataOK N S B L)
    (hSd : S ≤ 2 ^ d) : ∀ (cps : List (ℕ × ℕ)) (k e : ℕ) (st : ℕ × ℕ × ℕ), k ≤ S →
      lc (N + 30 * k) e = true → Inv (N + 30 * k) st → (runC N S d L k e cps st).1 = true →
      Inv (N + 30 * (runC N S d L k e cps st).2.1) (runC N S d L k e cps st).2.2 := by
  intro cps
  induction cps with
  | nil => intro k e st _ _ hI _; simpa [runC] using hI
  | cons p rest ih =>
    intro k e st hk hlc hI h
    simp only [runC] at h ⊢
    split_ifs at h ⊢ with hc
    · obtain ⟨hk1, hk2, hlc'⟩ := hc
      obtain ⟨bc, bs⟩ := blk_eq (d := d) hN h30 hD hSd hk1.le hk2
      apply ih p.1 p.2 _ hk2 hlc' _ h
      exact stepC_ok (n := 30 * (p.1 - k)) (by omega) (by omega) (by omega) bc bs hI hlc hlc'

theorem runR_spec {N S B d : ℕ} {L : List (ℕ × ℕ)} (hN : 30 ∣ N) (h30 : 30 ≤ N) (hD : DataOK N S B L)
    (hSd : S ≤ 2 ^ d) : ∀ (cps : List (ℕ × ℕ)) (k e : ℕ) (st : ℕ × ℕ × ℕ), k ≤ S →
      lc (N + 30 * k) e = true → Inv (N + 30 * k) st → (runR N S d L k e cps st).1 = true →
      Inv (N + 30 * (runR N S d L k e cps st).2.1) (runR N S d L k e cps st).2.2 ∧
      CovR (N + 30 * k) (N + 30 * (runR N S d L k e cps st).2.1) := by
  intro cps
  induction cps with
  | nil => intro k e st _ _ hI _; simp only [runR]; exact ⟨hI, CovR.refl _⟩
  | cons p rest ih =>
    intro k e st hk hlc hI h
    simp only [runR] at h ⊢
    split_ifs at h ⊢ with hc
    · obtain ⟨hk1, hk2, hlc', hch⟩ := hc
      obtain ⟨bc, _⟩ := blk_eq (d := d) hN h30 hD hSd hk1.le hk2
      have hI' := stepR_ok (n := 30 * (p.1 - k)) (by omega) (by omega) bc hI hlc hlc'
      have hcov : CovR (N + 30 * k) (N + 30 * p.1) := by
        refine chk_ok hch hlc' hI.1 ?_
        have := hI'.2
        simpa [stepR] using this
      obtain ⟨i1, i2⟩ := ih p.1 p.2 _ hk2 hlc' hI' h
      exact ⟨i1, hcov.trans i2⟩

/-! ### Start and finish -/

lemma Th_30 : Th 30 = Real.log 6469693230 := by
  have h : Th 30 = Real.log ((∏ j ∈ Finset.range 30, if (0 + j).Prime then j else 1 : ℕ) : ℝ) := by
    rw [Th, PSum, Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp [*]
    · intro j hj; split_ifs with hp
      · simp only [zero_add] at hp ⊢; exact_mod_cast hp.ne_zero
      · simp
  rw [h]; congr 1

lemma inv_30 {e : ℕ} (he : lc 6469693230 e = true) : Inv 30 (e, e + 1, 0) := by
  obtain ⟨h1, h2⟩ := lc_spec he (by norm_num)
  simp only [Inv, Th_30]
  push_cast at h1 h2 ⊢
  constructor <;> linarith

lemma Inv_cast {t t' : ℕ} {st : ℕ × ℕ × ℕ} (h : t = t') (hI : Inv t st) : Inv t' st := h ▸ hI

lemma CovR_cast {a b a' b' : ℕ} (h : CovR a b) (ha : a = a') (hb : b = b') : CovR a' b' := by
  subst ha hb; exact h

/-! ### Data -/

set_option maxRecDepth 100000 in
def L30 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1)]
set_option maxRecDepth 100000 in
def L876 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374)]
set_option maxRecDepth 100000 in
def LB : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565),(1009,370),(1013,439),(1019,34),(1021,987),(1031,653),(1033,792),(1039,381),(1049,35),(1051,1016),(1061,672),(1063,815),(1069,392),(1087,616),(1091,691),(1093,838),(1097,256),(1103,478),(1109,37),(1117,633),(1123,861),(1129,414),(1151,729),(1153,884),(1163,504),(1171,1132),(1181,748),(1187,277),(1193,517),(1201,1161),(1213,930),(1217,284),(1223,530),(1229,41),(1231,1190),(1237,701),(1249,458),(1259,42),(1277,298),(1279,469),(1283,556),(1289,43),(1291,1248),(1297,735),(1301,824),(1303,999),(1307,305),(1319,44),(1321,1277),(1327,752),(1361,862),(1367,319),(1373,595),(1381,1335),(1399,513),(1409,47),(1423,1091),(1427,333),(1429,524),(1433,621),(1439,48),(1447,820),(1451,919),(1453,1114),(1459,535),(1471,1422),(1481,938),(1483,1137),(1487,347),(1489,546),(1493,647),(1499,50),(1511,957),(1523,660),(1531,1480),(1543,1183),(1549,568),(1553,673),(1559,52),(1567,888),(1571,995),(1579,579),(1583,686),(1597,905),(1601,1014),(1607,375),(1609,590),(1613,699),(1619,54),(1621,1567),(1627,922),(1637,382),(1657,939),(1663,1275),(1667,389),(1669,612),(1693,1298),(1697,396),(1699,623),(1709,57),(1721,1090),(1723,1321),(1733,751),(1741,1683),(1747,990),(1753,1344),(1759,645),(1777,1007),(1783,1367),(1787,417),(1789,656),(1801,1741),(1811,1147),(1823,790),(1831,1770),(1847,431),(1861,1799),(1867,1058),(1871,1185),(1873,1436),(1877,438),(1879,689),(1889,63),(1901,1204),(1907,445),(1913,829),(1931,1223),(1933,1482),(1949,65),(1951,1886),(1973,855),(1979,66),(1987,1126),(1993,1528),(1997,466),(1999,733),(2003,868),(2011,1944),(2017,1143),(2027,473),(2029,744),(2039,68),(2053,1574),(2063,894),(2069,69),(2081,1318),(2083,1597),(2087,487),(2089,766),(2099,70),(2111,1337),(2113,1620),(2129,71),(2131,2060),(2137,1211),(2141,1356),(2143,1643),(2153,933),(2161,2089),(2179,799),(2203,1689),(2207,515),(2213,959),(2221,2147),(2237,522),(2239,821),(2243,972),(2251,2176),(2267,529),(2269,832),(2273,985),(2281,2205),(2287,1296),(2293,1758),(2297,536),(2309,77),(2311,2234),(2333,1011),(2339,78),(2341,2263),(2347,1330),(2351,1489),(2357,550),(2371,2292),(2377,1347),(2381,1508),(2383,1827),(2389,876),(2393,1037),(2399,80),(2411,1527),(2417,564),(2423,1050),(2437,1381),(2441,1546),(2447,571),(2459,82),(2467,1398),(2473,1896),(2477,578),(2503,1919),(2521,2437),(2531,1603),(2539,931),(2543,1102),(2549,85),(2551,2466),(2557,1449),(2579,86),(2591,1641),(2593,1988),(2609,87),(2617,1483),(2621,1660),(2633,1141),(2647,1500),(2657,620),(2659,975),(2663,1154),(2671,2582),(2677,1517),(2683,2057),(2687,627),(2689,986),(2693,1167),(2699,90),(2707,1534),(2711,1717),(2713,2080),(2719,997),(2729,91),(2731,2640),(2741,1736),(2749,1008),(2753,1193),(2767,1568),(2777,648),(2789,93),(2791,2698),(2797,1585),(2801,1774),(2803,2149),(2819,94),(2833,2172),(2837,662),(2843,1232),(2851,2756),(2857,1619),(2861,1812),(2879,96),(2887,1636),(2897,676),(2903,1258),(2909,97),(2917,1653),(2927,683),(2939,98),(2953,2264),(2957,690),(2963,1284),(2969,99),(2971,2872),(2999,100),(3001,2901),(3011,1907),(3019,1107),(3023,1310),(3037,1721),(3041,1926),(3049,1118),(3061,2959),(3067,1738),(3079,1129),(3083,1336),(3089,103),(3109,1140),(3119,104),(3121,3017),(3137,732),(3163,2425),(3167,739),(3169,1162),(3181,3075),(3187,1806),(3191,2021),(3203,1388),(3209,107),(3217,1823),(3221,2040),(3229,1184),(3251,2059),(3253,2494),(3257,760),(3259,1195),(3271,3162),(3299,110),(3301,3191),(3307,1874),(3313,2540),(3319,1217),(3323,1440),(3329,111),(3331,3220),(3343,2563),(3347,781),(3359,112),(3361,3249),(3371,2135),(3373,2586),(3389,113),(3391,3278),(3407,795),(3413,1479),(3433,2632),(3449,115),(3457,1959),(3461,2192),(3463,2655),(3467,809),(3469,1272),(3491,2211),(3499,1283),(3511,3394),(3517,1993),(3527,823),(3529,1294),(3533,1531),(3539,118),(3541,3423),(3547,2010),(3557,830),(3559,1305),(3571,3452),(3581,2268),(3583,2747),(3593,1557),(3607,2044),(3613,2770),(3617,844),(3623,1570),(3631,3510),(3637,2061),(3643,2793),(3659,122),(3671,2325),(3673,2816),(3677,858),(3691,3568),(3697,2095),(3701,2344),(3709,1360),(3719,124),(3727,2112),(3733,2862),(3739,1371),(3761,2382),(3767,879),(3769,1382),(3779,126),(3793,2908),(3797,886),(3803,1648),(3821,2420),(3823,2931),(3833,1661),(3847,2180),(3851,2439),(3853,2954),(3863,1674),(3877,2197),(3881,2458),(3889,1426),(3907,2214),(3911,2477),(3917,914),(3919,1437),(3923,1700),(3929,131),(3931,3800),(3943,3023),(3947,921),(3967,2248),(3989,133),(4001,2534),(4003,3069),(4007,935),(4013,1739),(4019,134),(4021,3887),(4027,2282),(4049,135),(4051,3916),(4057,2299),(4073,1765),(4079,136),(4091,2591),(4093,3138),(4099,1503),(4111,3974),(4127,963),(4129,1514),(4133,1791),(4139,138),(4153,3184),(4157,970),(4159,1525),(4177,2367),(4201,4061),(4211,2667),(4217,984),(4219,1547),(4229,141),(4231,4090),(4241,2686),(4243,3253),(4253,1843),(4259,142),(4261,4119),(4271,2705),(4273,3276),(4283,1856),(4289,143),(4297,2435),(4327,2452),(4337,1012),(4339,1591),(4349,145),(4357,2469),(4363,3345),(4373,1895),(4391,2781),(4397,1026),(4409,147),(4421,2800),(4423,3391),(4441,4293),(4447,2520),(4451,2819),(4457,1040),(4463,1934),(4481,2838),(4483,3437),(4493,1947),(4507,2554),(4513,3460),(4517,1054),(4519,1657),(4523,1960),(4547,1061),(4549,1668),(4561,4409),(4567,2588),(4583,1986),(4591,4438),(4597,2605),(4603,3529),(4621,4467),(4637,1082),(4639,1701),(4643,2012),(4649,155),(4651,4496),(4657,2639),(4663,3575),(4673,2025),(4679,156),(4691,2971),(4703,2038),(4721,2990),(4723,3621),(4729,1734),(4733,2051),(4751,3009),(4759,1745),(4783,3667),(4787,1117),(4789,1756),(4793,2077),(4799,160),(4801,4641),(4813,3690),(4817,1124),(4831,4670),(4861,4699),(4871,3085),(4877,1138),(4889,163),(4903,3759),(4909,1800),(4919,164),(4931,3123),(4933,3782),(4937,1152),(4943,2142),(4951,4786),(4957,2809),(4967,1159),(4969,1822),(4973,2155),(4987,2826),(4993,3828),(4999,1833),(5003,2168),(5009,167),(5011,4844),(5021,3180),(5023,3851),(5039,168),(5051,3199),(5059,1855),(5077,2877),(5081,3218),(5087,1187),(5099,170),(5101,4931),(5107,2894),(5113,3920),(5119,1877),(5147,1201),(5153,2233),(5167,2928),(5171,3275),(5179,1899),(5189,173),(5197,2945),(5209,1910),(5227,2962),(5231,3313),(5233,4012),(5237,1222),(5261,3332),(5273,2285),(5279,176),(5281,5105),(5297,1236),(5303,2298),(5309,177),(5323,4081),(5333,2311),(5347,3030),(5351,3389),(5381,3408),(5387,1257),(5393,2337),(5399,180),(5407,3064),(5413,4150),(5417,1264),(5419,1987),(5431,5250),(5437,3081),(5441,3446),(5443,4173),(5449,1998),(5471,3465),(5477,1278),(5479,2009),(5483,2376),(5501,3484),(5503,4219),(5507,1285),(5519,184),(5521,5337),(5527,3132),(5531,3503),(5557,3149),(5563,4265),(5569,2042),(5573,2415),(5581,5395),(5591,3541),(5623,4311),(5639,188),(5641,5453),(5647,3200),(5651,3579),(5653,4334),(5657,1320),(5659,2075),(5669,189),(5683,4357),(5689,2086),(5693,2467),(5701,5511),(5711,3617),(5717,1334),(5737,3251),(5741,3636),(5743,4403),(5749,2108),(5779,2119),(5783,2506),(5791,5598),(5801,3674),(5807,1355),(5813,2519),(5821,5627),(5827,3302),(5839,2141),(5843,2532),(5849,195),(5851,5656),(5857,3319),(5861,3712),(5867,1369),(5869,2152),(5879,196),(5881,5685),(5897,1376),(5903,2558),(5923,4541),(5927,1383),(5939,198),(5953,4564),(5981,3788),(5987,1397),(6007,3404),(6011,3807),(6029,201),(6037,3421),(6043,4633),(6047,1411),(6053,2623),(6067,3438),(6073,4656),(6079,2229),(6089,203),(6091,5888),(6101,3864),(6113,2649),(6121,5917),(6131,3883),(6133,4702),(6143,2662),(6151,5946),(6163,4725),(6173,2675),(6197,1446),(6199,2273),(6203,2688),(6211,6004),(6217,3523),(6221,3940),(6229,2284),(6247,3540),(6257,1460),(6263,2714),(6269,209),(6271,6062),(6277,3557),(6287,1467),(6299,210),(6301,6091),(6311,3997),(6317,1474),(6323,2740),(6329,211),(6337,3591),(6343,4863),(6353,2753),(6359,212),(6361,6149),(6367,3608),(6373,4886),(6379,2339),(6389,213),(6397,3625),(6421,6207),(6427,3642),(6449,215),(6451,6236),(6469,2372),(6473,2805),(6481,6265),(6491,4111),(6521,4130),(6529,2394),(6547,3710),(6551,4149),(6553,5024),(6563,2844),(6569,219),(6571,6352),(6577,3727),(6581,4168),(6599,220),(6607,3744),(6619,2427),(6637,3761),(6653,2883),(6659,222),(6661,6439),(6673,5116),(6679,2449),(6689,223),(6691,6468),(6701,4244),(6703,5139),(6709,2460),(6719,224),(6733,5162),(6737,1572),(6761,4282),(6763,5185),(6779,226),(6781,6555),(6791,4301),(6793,5208),(6803,2948),(6823,5231),(6827,1593),(6829,2504),(6833,2961),(6841,6613),(6857,1600),(6863,2974),(6869,229),(6871,6642),(6883,5277),(6899,230),(6907,3914),(6911,4377),(6917,1614),(6947,1621),(6949,2548),(6959,232),(6961,6729),(6967,3948),(6971,4415),(6977,1628),(6983,3026),(6991,6758),(6997,3965),(7001,4434),(7013,3039),(7019,234),(7027,3982),(7039,2581),(7043,3052),(7057,3999),(7069,2592),(7079,236),(7103,3078),(7109,237),(7121,4510),(7127,1663),(7129,2614),(7151,4529),(7159,2625),(7177,4067),(7187,1677),(7193,3117),(7207,4084),(7211,4567),(7213,5530),(7219,2647),(7229,241),(7237,4101),(7243,5553),(7247,1691),(7253,3143),(7283,3156),(7297,4135),(7307,1705),(7309,2680),(7321,7077),(7331,4643),(7333,5622),(7349,245),(7351,7106),(7369,2702),(7393,5668),(7411,7164),(7417,4203),(7433,3221),(7451,4719),(7457,1740),(7459,2735),(7477,4237),(7481,4738),(7487,1747),(7489,2746),(7499,250),(7507,4254),(7517,1754),(7523,3260),(7529,251),(7537,4271),(7541,4776),(7547,1761),(7549,2768),(7559,252),(7561,7309),(7573,5806),(7577,1768),(7583,3286),(7589,253),(7591,7338),(7603,5829),(7607,1775),(7621,7367),(7639,2801),(7643,3312),(7649,255),(7669,2812),(7673,3325),(7681,7425),(7687,4356),(7691,4871),(7699,2823),(7703,3338),(7717,4373),(7723,5921),(7727,1803),(7741,7483),(7753,5944),(7757,1810),(7759,2845),(7789,2856),(7793,3377),(7817,1824),(7823,3390),(7829,261),(7841,4966),(7853,3403),(7867,4458),(7873,6036),(7877,1838),(7879,2889),(7883,3416),(7901,5004),(7907,1845),(7919,264),(7927,4492),(7933,6082),(7937,1852),(7949,265),(7951,7686),(7963,6105),(7993,6128),(8009,267),(8011,7744),(8017,4543),(8039,268),(8053,6174),(8059,2955),(8069,269),(8081,5118),(8087,1887),(8089,2966),(8093,3507),(8101,7831),(8111,5137),(8117,1894),(8123,3520),(8147,1901),(8161,7889),(8167,4628),(8171,5175),(8179,2999),(8191,7918),(8209,3010),(8219,274),(8221,7947),(8231,5213),(8233,6312),(8237,1922),(8243,3572),(8263,6335),(8269,3032),(8273,3585),(8287,4696),(8291,5251),(8293,6358),(8297,1936),(8311,8034),(8317,4713),(8329,3054),(8353,6404),(8363,3624),(8369,279),(8377,4747),(8387,1957),(8389,3076),(8419,3087),(8423,3650),(8429,281),(8431,8150),(8443,6473),(8447,1971),(8461,8179),(8467,4798),(8501,5384),(8513,3689),(8521,8237),(8527,4832),(8537,1992),(8539,3131),(8543,3702),(8563,6565),(8573,3715),(8581,8295),(8597,2006),(8599,3153),(8609,287),(8623,6611),(8627,2013),(8629,3164),(8641,8353),(8647,4900),(8663,3754),(8669,289),(8677,4917),(8681,5498),(8689,3186),(8693,3767),(8699,290),(8707,4934),(8713,6680),(8719,3197),(8731,8440),(8737,4951),(8741,5536),(8747,2041),(8753,3793),(8761,8469),(8779,3219),(8783,3806),(8803,6749),(8807,2055),(8819,294),(8821,8527),(8831,5593),(8837,2062),(8839,3241),(8849,295),(8861,5612),(8863,6795),(8867,2069),(8887,5036),(8893,6818),(8923,6841),(8929,3274),(8933,3871),(8941,8643),(8951,5669),(8963,3884),(8969,299),(8971,8672),(8999,300),(9001,8701),(9007,5104),(9011,5707),(9013,6910),(9029,301),(9041,5726),(9043,6933),(9049,3318),(9059,302),(9067,5138),(9091,8788),(9103,6979),(9109,3340),(9127,5172),(9133,7002),(9137,2132),(9151,8846),(9157,5189),(9161,5802),(9173,3975),(9181,8875),(9187,5206),(9199,3373),(9203,3988),(9209,307),(9221,5840),(9227,2153),(9239,308),(9241,8933),(9257,2160),(9277,5257),(9281,5878),(9283,7117),(9293,4027),(9311,5897),(9319,3417),(9323,4040),(9337,5291),(9341,5916),(9343,7163),(9349,3428),(9371,5935),(9377,2188),(9391,9078),(9397,5325),(9403,7209),(9413,4079),(9419,314),(9421,9107),(9431,5973),(9433,7232),(9437,2202),(9439,3461),(9461,5992),(9463,7255),(9467,2209),(9473,4105),(9479,316),(9491,6011),(9497,2216),(9511,9194),(9521,6030),(9533,4131),(9539,318),(9547,5410),(9551,6049),(9587,2237),(9601,9281),(9613,7370),(9619,3527),(9623,4170),(9629,321),(9631,9310),(9643,7393),(9649,3538),(9661,9339),(9677,2258),(9679,3549),(9689,323),(9697,5495),(9719,324),(9721,9397),(9733,7462),(9739,3571),(9743,4222),(9749,325),(9767,2279),(9769,3582),(9781,9455),(9787,5546),(9791,6201),(9803,4248),(9811,9484),(9817,5563),(9829,3604),(9833,4261),(9839,328),(9851,6239),(9857,2300),(9859,3615),(9871,9542),(9883,7577),(9887,2307),(9901,9571),(9907,5614),(9923,4300),(9929,331),(9931,9600),(9941,6296),(9949,3648),(9967,5648),(9973,7646),(10007,2335),(10009,3670),(10037,2342)]
set_option maxRecDepth 100000 in
def cp0 : List (ℕ × ℕ) := [(1,774227),(2,850900),(3,905299),(4,947495),(5,981972),(6,1011121),(7,1036371),(8,1058644),(9,1078567),(10,1096590),(11,1113044),(12,1128179),(13,1142193),(14,1155239),(15,1167443),(16,1178907),(17,1189716),(18,1199940),(19,1209639),(20,1218865),(21,1227662),(22,1236068),(23,1244116),(24,1251835),(25,1259251),(26,1266388),(27,1273265),(28,1279901)]
set_option maxRecDepth 100000 in
def cp1 : List (ℕ × ℕ) := [(1,1286311),(2,1292512),(3,1298515),(4,1304334),(5,1309979),(6,1315461),(7,1320788),(8,1325969),(9,1331012),(10,1335924),(11,1340711),(12,1345381),(13,1349937),(14,1354387),(15,1358734),(16,1362984),(17,1367140),(18,1371207),(19,1375188),(20,1379087),(21,1382907),(22,1386652),(23,1390323),(24,1393925),(25,1397460),(26,1400930),(27,1404337),(28,1407684),(29,1410973),(30,1414205),(31,1417383),(32,1420509),(33,1423584),(34,1426609),(35,1429587),(36,1432519),(37,1435406),(38,1438250),(40,1443812),(42,1449215),(44,1454468),(46,1459579),(48,1464556),(50,1469405),(52,1474132),(54,1478745),(56,1483247),(58,1487645),(60,1491943),(62,1496145),(64,1500256),(66,1504280),(68,1508219),(70,1512078),(72,1515861),(75,1521395),(78,1526773),(81,1532002),(84,1537090),(87,1542045),(90,1546873),(93,1551581),(96,1556175),(99,1560659),(102,1565040),(105,1569322),(109,1574884),(113,1580287),(117,1585540),(121,1590651),(125,1595628),(129,1600477),(133,1605204),(137,1609817)]
set_option maxRecDepth 100000 in
def cp2 : List (ℕ × ℕ) := [(141,1614319),(146,1619801),(151,1625128),(156,1630309),(161,1635352),(166,1640263),(171,1645051),(177,1650640),(183,1656069),(189,1661347),(195,1666481),(201,1671480),(207,1676349),(214,1681876),(221,1687247),(228,1692469),(235,1697550),(242,1702499),(250,1708000),(258,1713346),(266,1718545),(274,1723605),(283,1729140),(292,1734517),(301,1739746),(310,1744834),(320,1750332),(330,1755674),(340,1760869),(351,1766424),(362,1771820),(373,1777066),(385,1782628),(397,1788031),(409,1793284),(422,1798815),(435,1804189),(448,1809414),(462,1814884),(476,1820200),(491,1825735),(506,1831113),(522,1836685),(538,1842098),(555,1847684),(572,1853110),(590,1858690),(608,1864111),(627,1869669),(646,1875068),(666,1880589),(686,1885954),(707,1891428),(729,1896997),(751,1902407),(774,1907903),(798,1913472),(822,1918881),(847,1924356),(873,1929887),(900,1935464),(927,1940882),(955,1946341),(984,1951833),(1014,1957352),(1045,1962890),(1077,1968442),(1110,1974002),(1144,1979564),(1179,1985124),(1215,1990677),(1252,1996219),(1290,2001747),(1329,2007257)]
set_option maxRecDepth 100000 in
def cp3 : List (ℕ × ℕ) := [(1369,2012746),(1410,2018212),(1453,2023780),(1497,2029313),(1542,2034808),(1589,2040382),(1637,2045911),(1686,2051392),(1737,2056933),(1789,2062421),(1843,2067956),(1899,2073530),(1956,2079039),(2015,2084578),(2076,2090139),(2139,2095715),(2204,2101301),(2270,2106809),(2338,2112321),(2409,2117910),(2482,2123489),(2557,2129054),(2634,2134602),(2713,2140130),(2795,2145703),(2879,2151245),(2966,2156820),(3055,2162357),(3147,2167915),(3242,2173489),(3340,2179071),(3441,2184657),(3545,2190241),(3652,2195819),(3762,2201387),(3875,2206941),(3992,2212525),(4112,2218086),(4236,2223665),(4363,2229213),(4494,2234771),(4629,2240333),(4768,2245893),(4911,2251448),(5059,2257030),(5211,2262596),(5368,2268179),(5529,2273737),(5695,2279302),(5866,2284868),(6042,2290431),(6224,2296017),(6411,2301589),(6604,2307173),(6802,2312735),(7006,2318299),(7217,2323888),(7434,2329468),(7657,2335035),(7887,2340611),(8124,2346189),(8368,2351765),(8619,2357335),(8878,2362915),(9145,2368500),(9420,2374085),(9703,2379666),(9994,2385237),(10294,2390814),(10603,2396391),(10921,2401964),(11249,2407545),(11587,2413129),(11935,2418711)]
set_option maxRecDepth 100000 in
def cp4 : List (ℕ × ℕ) := [(12293,2424286),(12662,2429866),(13042,2435445),(13434,2441032),(13837,2446610),(14252,2452186),(14680,2457770),(15121,2463356),(15575,2468940),(16043,2474528),(16384,2478498)]
set_option maxRecDepth 100000 in
def cp5 : List (ℕ × ℕ) := [(492,2484083),(999,2489671),(1521,2495257),(2059,2500846),(2613,2506434),(3183,2512016),(3770,2517597),(4375,2523182),(4998,2528766),(5640,2534352),(6301,2539937),(6982,2545523),(7683,2551106),(8405,2556689),(9149,2562274),(9915,2567857),(10704,2573441),(11517,2579027),(12354,2584611)]
set_option maxRecDepth 100000 in
def cp6 : List (ℕ × ℕ) := [(13217,2590200),(14105,2595784),(15020,2601370),(15962,2606954),(16933,2612542),(17933,2618129),(18963,2623717),(20024,2629305),(21117,2634894),(22242,2640479),(23401,2646065),(24595,2651653),(25825,2657241),(27092,2662830),(28397,2668419),(29741,2674007),(31125,2679594),(32551,2685183),(34019,2690769)]
set_option maxRecDepth 100000 in
def cp7 : List (ℕ × ℕ) := [(35531,2696355),(37089,2701943),(38694,2707533),(40347,2713121),(42049,2718708),(43802,2724295),(45606,2729877),(47447,2735409),(49326,2740892),(51243,2746328),(53198,2751714),(55192,2757055),(57225,2762349),(59298,2767599),(61411,2772804),(63564,2777964),(65536,2782570)]
set_option maxRecDepth 100000 in
def cp8 : List (ℕ × ℕ) := [(2231,2787649),(4504,2792688),(6819,2797685),(9177,2802642),(11578,2807560),(14022,2812438),(16510,2817278),(19042,2822079),(21619,2826844),(24241,2831571),(26909,2836264),(29623,2840920),(32383,2845541),(35190,2850128),(38044,2854680),(40946,2859199),(43896,2863684),(46895,2868138),(49943,2872559)]
set_option maxRecDepth 100000 in
def cp9 : List (ℕ × ℕ) := [(53040,2876948),(56187,2881306),(59385,2885633),(62633,2889930),(65536,2893689)]
set_option maxRecDepth 100000 in
def cp10 : List (ℕ × ℕ) := [(3345,2897930),(6742,2902142),(10192,2906325),(13695,2910480),(17251,2914607),(20861,2918706),(24525,2922777),(28244,2926822),(32018,2930840),(35848,2934832),(39734,2938799),(43676,2942739),(47675,2946654),(51731,2950544),(55845,2954409),(60017,2958249),(64248,2962066),(65536,2963213)]
set_option maxRecDepth 100000 in
def cp11 : List (ℕ × ℕ) := [(4308,2966999),(8676,2970762),(13104,2974502),(17593,2978219),(22143,2981913),(26755,2985586),(31429,2989237),(36165,2992865),(40964,2996472),(45826,3000058),(50752,3003623),(55743,3007167),(60798,3010691),(65536,3013935)]
set_option maxRecDepth 100000 in
def cp12 : List (ℕ × ℕ) := [(5181,3017420),(10428,3020885),(15742,3024330),(21123,3027757),(26571,3031163),(32087,3034551),(37672,3037921),(43325,3041271),(49048,3044604),(54840,3047918),(60703,3051214),(65536,3053889)]
set_option maxRecDepth 100000 in
def cp13 : List (ℕ × ℕ) := [(5991,3057153),(12054,3060400),(18189,3063630),(24396,3066842),(30676,3070038),(37029,3073216),(43456,3076379),(49958,3079525),(56534,3082654),(63186,3085768),(65536,3086856)]
set_option maxRecDepth 100000 in
def cp14 : List (ℕ × ℕ) := [(6754,3089949),(13584,3093025),(20491,3096087),(27475,3099132),(34537,3102163),(41677,3105179),(48896,3108179),(56194,3111166),(63572,3114137),(65536,3114920)]
set_option maxRecDepth 100000 in
def cp15 : List (ℕ × ℕ) := [(7479,3117873),(15039,3120812),(22680,3123737),(30402,3126648),(38206,3129544),(46093,3132427),(54063,3135297),(62116,3138153),(65536,3139352)]
set_option maxRecDepth 100000 in
def cp16 : List (ℕ × ℕ) := [(8173,3142189),(16431,3145013),(24774,3147824),(33202,3150621),(41716,3153406),(50317,3156178),(59005,3158938),(65536,3160986)]
set_option maxRecDepth 100000 in
def cp17 : List (ℕ × ℕ) := [(8841,3163724),(17770,3166449),(26788,3169162),(35895,3171863),(45092,3174553),(54379,3177230),(63757,3179895),(65536,3180397)]
set_option maxRecDepth 100000 in
def cp18 : List (ℕ × ℕ) := [(9487,3183048),(19065,3185689),(28736,3188317),(38499,3190935),(48356,3193541),(58306,3196136),(65536,3197999)]
set_option maxRecDepth 100000 in
def cp19 : List (ℕ × ℕ) := [(10113,3200575),(20321,3203140),(30624,3205694),(41023,3208238),(51518,3210771),(62110,3213293),(65536,3214102)]
set_option maxRecDepth 100000 in
def cp20 : List (ℕ × ℕ) := [(10721,3216610),(21540,3219108),(32458,3221596),(43475,3224074),(54591,3226541),(65536,3228940)]
set_option maxRecDepth 100000 in
def cp21 : List (ℕ × ℕ) := [(11314,3231388),(22729,3233826),(34246,3236254),(45865,3238672),(57586,3241081),(65536,3242698)]
set_option maxRecDepth 100000 in
def cp22 : List (ℕ × ℕ) := [(11894,3245091),(23891,3247474),(35992,3249849),(48198,3252213),(60509,3254569),(65536,3255523)]
set_option maxRecDepth 100000 in
def cp23 : List (ℕ × ℕ) := [(12460,3257865),(25026,3260199),(37699,3262524),(50480,3264840),(63368,3267147),(65536,3267532)]
set_option maxRecDepth 100000 in
def cp24 : List (ℕ × ℕ) := [(13015,3269829),(26139,3272118),(39372,3274397),(52715,3276668),(65536,3278825)]
set_option maxRecDepth 100000 in
def cp25 : List (ℕ × ℕ) := [(13559,3281079),(27229,3283325),(41011,3285563),(54906,3287793),(65536,3289481)]
set_option maxRecDepth 100000 in
def cp26 : List (ℕ × ℕ) := [(14093,3291696),(28300,3293903),(42621,3296102),(57057,3298293),(65536,3299568)]
set_option maxRecDepth 100000 in
def cp27 : List (ℕ × ℕ) := [(14619,3301747),(29354,3303917),(44205,3306080),(59173,3308236),(65536,3309144)]
set_option maxRecDepth 100000 in
def cp28 : List (ℕ × ℕ) := [(15135,3311289),(30388,3313425),(45760,3315555),(61251,3317676),(65536,3318259)]
set_option maxRecDepth 100000 in
def cp29 : List (ℕ × ℕ) := [(15644,3320371),(31408,3322476),(47293,3324574),(63299,3326664),(65536,3326955)]
set_option maxRecDepth 100000 in
def cp30 : List (ℕ × ℕ) := [(16145,3329037),(32412,3331112),(48802,3333180),(65316,3335240),(65536,3335268)]
set_option maxRecDepth 100000 in
def cp31 : List (ℕ × ℕ) := [(16639,3337321),(33402,3339368),(50290,3341408),(65536,3343231)]
set_option maxRecDepth 100000 in
def cp32 : List (ℕ × ℕ) := [(17126,3345257),(34379,3347278),(51758,3349291),(65536,3350872)]
set_option maxRecDepth 100000 in
def cp33 : List (ℕ × ℕ) := [(17607,3352873),(35343,3354868),(53207,3356856),(65536,3358216)]
set_option maxRecDepth 100000 in
def cp34 : List (ℕ × ℕ) := [(18082,3360193),(36295,3362164),(54638,3364129),(65536,3365286)]
set_option maxRecDepth 100000 in
def cp35 : List (ℕ × ℕ) := [(18552,3367240),(37236,3369188),(56052,3371130),(65536,3372101)]
set_option maxRecDepth 100000 in
def cp36 : List (ℕ × ℕ) := [(19016,3374033),(38165,3375959),(57449,3377879),(65536,3378679)]
set_option maxRecDepth 100000 in
def cp37 : List (ℕ × ℕ) := [(19475,3380590),(39085,3382496),(58831,3384395),(65536,3385035)]
set_option maxRecDepth 100000 in
def cp38 : List (ℕ × ℕ) := [(19928,3386927),(39994,3388812),(60197,3390692),(65536,3391185)]
set_option maxRecDepth 100000 in
def cp39 : List (ℕ × ℕ) := [(20378,3393058),(40894,3394924),(61550,3396785),(65536,3397142)]
set_option maxRecDepth 100000 in
def cp40 : List (ℕ × ℕ) := [(20822,3398995),(41785,3400844),(62888,3402686),(65536,3402916)]
set_option maxRecDepth 100000 in
def cp41 : List (ℕ × ℕ) := [(21263,3404752),(42667,3406583),(64214,3408408),(65536,3408519)]
set_option maxRecDepth 100000 in
def cp42 : List (ℕ × ℕ) := [(21699,3410338),(43541,3412152),(65527,3413960),(65536,3413961)]
set_option maxRecDepth 100000 in
def cp43 : List (ℕ × ℕ) := [(22131,3415764),(44407,3417562),(65536,3419251)]
set_option maxRecDepth 100000 in
def cp44 : List (ℕ × ℕ) := [(22559,3421038),(45264,3422820),(65536,3424397)]
set_option maxRecDepth 100000 in
def cp45 : List (ℕ × ℕ) := [(22983,3426168),(46114,3427935),(65536,3429406)]
set_option maxRecDepth 100000 in
def cp46 : List (ℕ × ℕ) := [(23404,3431163),(46958,3432915),(65536,3434286)]
set_option maxRecDepth 100000 in
def cp47 : List (ℕ × ℕ) := [(23822,3436029),(47795,3437767),(65536,3439043)]
set_option maxRecDepth 100000 in
def cp48 : List (ℕ × ℕ) := [(24236,3440773),(48624,3442497),(65536,3443684)]
set_option maxRecDepth 100000 in
def cp49 : List (ℕ × ℕ) := [(24647,3445400),(49448,3447112),(65536,3448214)]
set_option maxRecDepth 100000 in
def cp50 : List (ℕ × ℕ) := [(25055,3449917),(50265,3451615),(65536,3452637)]
set_option maxRecDepth 100000 in
def cp51 : List (ℕ × ℕ) := [(25459,3454328),(51075,3456014),(65536,3456959)]
set_option maxRecDepth 100000 in
def cp52 : List (ℕ × ℕ) := [(25861,3458638),(51880,3460312),(65536,3461185)]
set_option maxRecDepth 100000 in
def cp53 : List (ℕ × ℕ) := [(26260,3462852),(34467,3463370)]
set_option maxRecDepth 100000 in
def cp54 : List (ℕ × ℕ) := [(34481,3463371),(34496,3463372),(34508,3463373),(34521,3463374),(34533,3463374),(34542,3463375),(34554,3463376),(34564,3463376),(34576,3463377),(34591,3463378),(34605,3463379),(34618,3463380),(34633,3463381),(34651,3463382),(34668,3463383),(34686,3463384),(34707,3463385),(34726,3463387),(34739,3463387),(34748,3463388),(34759,3463389),(34772,3463389),(34783,3463390),(34798,3463391),(34810,3463392),(34827,3463393),(34843,3463394),(34859,3463395),(34873,3463396),(34889,3463397),(34907,3463398),(34926,3463399),(34943,3463400),(34961,3463401),(34975,3463402),(34988,3463403),(35002,3463404),(35015,3463405),(35033,3463406),(35051,3463407),(35073,3463408),(35099,3463410),(35124,3463412),(35149,3463413),(35174,3463415),(35202,3463417),(35229,3463418),(35259,3463420),(35290,3463422),(35323,3463424),(35356,3463426),(35391,3463428),(35423,3463430),(35456,3463433),(35495,3463435),(35530,3463437),(35566,3463439),(35599,3463442),(35631,3463444),(35662,3463446),(35692,3463447),(35724,3463449),(35759,3463452),(35792,3463454),(35828,3463456),(35860,3463458),(35888,3463460),(35915,3463461),(35943,3463463),(35966,3463465),(35991,3463466),(36018,3463468),(36041,3463469),(36061,3463471),(36078,3463472),(36093,3463473),(36108,3463474),(36127,3463475),(36145,3463476),(36164,3463477),(36181,3463478),(36201,3463479),(36225,3463481),(36246,3463482),(36264,3463483),(36280,3463484),(36296,3463485),(36314,3463487),(36337,3463488),(36361,3463490),(36383,3463491),(36404,3463492),(36422,3463493),(36442,3463495),(36460,3463496),(36479,3463497),(36497,3463498),(36517,3463499),(36541,3463501),(36571,3463503),(36606,3463505),(36640,3463507),(36673,3463509),(36704,3463511),(36736,3463513),(36767,3463515),(36803,3463517),(36835,3463519),(36873,3463522),(36915,3463524),(36962,3463527),(37012,3463531),(37058,3463533),(37103,3463536),(37146,3463539),(37181,3463541),(37220,3463544),(37253,3463546),(37281,3463548),(37314,3463550),(37349,3463552),(37386,3463554),(37432,3463557),(37481,3463560),(37537,3463564),(37588,3463567),(37639,3463570),(37685,3463573),(37728,3463576),(37775,3463579),(37826,3463582),(37869,3463585),(37913,3463587),(37948,3463590),(37983,3463592),(38022,3463594),(38061,3463597),(38099,3463599),(38133,3463601),(38163,3463603),(38198,3463605),(38228,3463607),(38262,3463609),(38299,3463612),(38340,3463614),(38390,3463617),(38442,3463621),(38492,3463624),(38531,3463626),(38572,3463629),(38613,3463631),(38660,3463634),(38712,3463638),(38767,3463641),(38821,3463644),(38875,3463648),(38928,3463651),(38973,3463654),(39016,3463657),(39061,3463660),(39108,3463663),(39155,3463665),(39207,3463669),(39256,3463672),(39305,3463675),(39348,3463678),(39396,3463681),(39449,3463684),(39502,3463687),(39559,3463691),(39617,3463695),(39675,3463698),(39736,3463702),(39795,3463706),(39853,3463709),(39909,3463713),(39964,3463716),(40022,3463720),(40088,3463724),(40149,3463728),(40212,3463732),(40279,3463736),(40348,3463741),(40418,3463745),(40490,3463749),(40566,3463754),(40646,3463759),(40725,3463764),(40804,3463769),(40882,3463774),(40959,3463779),(41033,3463784),(41113,3463789),(41194,3463794),(41279,3463799),(41353,3463804),(41422,3463808),(41489,3463812),(41554,3463816),(41623,3463821),(41691,3463825),(41761,3463829),(41826,3463834),(41884,3463837),(41941,3463841),(41998,3463844),(42056,3463848),(42114,3463852),(42169,3463855),(42223,3463858),(42274,3463862),(42328,3463865),(42385,3463869),(42444,3463872),(42507,3463876),(42576,3463881),(42647,3463885),(42721,3463890),(42798,3463895),(42870,3463899),(42943,3463904),(43011,3463908),(43077,3463912),(43147,3463917),(43217,3463921),(43283,3463925),(43343,3463929),(43397,3463932),(43455,3463936),(43516,3463940),(43580,3463944),(43648,3463948),(43715,3463952),(43783,3463957),(43847,3463961),(43910,3463965),(43972,3463968),(44035,3463972),(44100,3463976),(44166,3463981),(44233,3463985),(44308,3463990),(44393,3463995),(44476,3464000),(44562,3464005),(44642,3464010),(44724,3464016),(44807,3464021),(44885,3464026),(44962,3464031),(45046,3464036),(45135,3464041),(45224,3464047),(45314,3464053),(45408,3464059),(45499,3464064),(45592,3464070),(45687,3464076),(45793,3464083),(45896,3464089),(45999,3464096),(46102,3464102),(46202,3464108),(46306,3464115)]
set_option maxRecDepth 100000 in
def cp55 : List (ℕ × ℕ) := [(46413,3464122),(46517,3464128),(46626,3464135),(46728,3464141),(46839,3464148),(46952,3464156),(47057,3464162),(47154,3464168),(47247,3464174),(47336,3464180),(47429,3464185),(47524,3464191),(47618,3464197),(47708,3464203),(47798,3464209),(47885,3464214),(47984,3464220),(48098,3464227),(48197,3464234),(48295,3464240),(48394,3464246),(48499,3464253),(48595,3464259),(48692,3464265),(48780,3464270),(48870,3464276),(48959,3464281),(49044,3464287),(49129,3464292),(49208,3464297),(49296,3464303),(49378,3464308),(49461,3464313),(49552,3464319),(49653,3464325),(49754,3464331),(49860,3464338),(49968,3464345),(50077,3464352),(50187,3464359),(50291,3464365),(50398,3464372),(50515,3464379),(50625,3464386),(50733,3464393),(50849,3464400),(50967,3464407),(51083,3464415),(51196,3464422),(51300,3464428),(51406,3464435),(51524,3464442),(51648,3464450),(51773,3464458),(51899,3464466),(52018,3464473),(52136,3464481),(52254,3464488),(52368,3464495),(52479,3464502),(52587,3464509),(52684,3464515),(52778,3464521),(52869,3464527),(52957,3464532),(53050,3464538),(53148,3464544),(53249,3464550),(53358,3464557),(53467,3464564),(53568,3464570),(53668,3464577),(53763,3464583),(53856,3464588),(53951,3464594),(54047,3464600),(54140,3464606),(54233,3464612),(54324,3464618),(54411,3464623),(54500,3464629),(54587,3464634),(54679,3464640),(54760,3464645),(54843,3464650),(54920,3464655),(54992,3464660),(55071,3464665),(55155,3464670),(55253,3464676),(55353,3464682),(55457,3464689),(55551,3464695),(55647,3464701),(55741,3464706),(55830,3464712),(55923,3464718),(56015,3464724),(56097,3464729),(56181,3464734),(56266,3464739),(56347,3464744),(56435,3464750),(56524,3464755),(56602,3464760),(56665,3464764),(56724,3464768),(56789,3464772),(56854,3464776),(56919,3464780),(56987,3464784),(57054,3464789),(57116,3464792),(57185,3464797),(57254,3464801),(57320,3464805),(57389,3464810),(57455,3464814),(57529,3464818),(57607,3464823),(57686,3464828),(57771,3464833),(57858,3464839),(57940,3464844),(58026,3464849),(58110,3464855),(58196,3464860),(58284,3464866),(58366,3464871),(58454,3464876),(58543,3464882),(58635,3464887),(58727,3464893),(58816,3464899),(58904,3464904),(58981,3464909),(59058,3464914),(59130,3464918),(59195,3464922),(59267,3464927),(59331,3464931),(59395,3464935),(59461,3464939),(59536,3464944),(59618,3464949),(59705,3464954),(59788,3464960),(59876,3464965),(59961,3464970),(60045,3464976),(60136,3464981),(60230,3464987),(60322,3464993),(60415,3464999),(60508,3465005),(60600,3465010),(60692,3465016),(60783,3465022),(60871,3465027),(60967,3465033),(61059,3465039),(61149,3465045),(61242,3465050),(61341,3465057),(61432,3465062),(61522,3465068),(61615,3465074),(61699,3465079),(61783,3465084),(61869,3465090),(61961,3465095),(62058,3465101),(62154,3465107),(62254,3465114),(62346,3465119),(62445,3465126),(62548,3465132),(62650,3465138),(62752,3465145),(62846,3465151),(62933,3465156),(63012,3465161),(63088,3465166),(63165,3465171),(63238,3465175),(63317,3465180),(63401,3465185),(63484,3465190),(63563,3465195),(63647,3465201),(63729,3465206),(63811,3465211),(63892,3465216),(63972,3465221),(64052,3465226),(64137,3465231),(64221,3465236),(64307,3465242),(64392,3465247),(64481,3465253),(64564,3465258),(64648,3465263),(64732,3465268),(64817,3465274),(64892,3465278),(64964,3465283),(65041,3465288),(65125,3465293),(65218,3465299),(65310,3465304),(65405,3465310),(65504,3465317),(65536,3465319)]
set_option maxRecDepth 100000 in
def cp56 : List (ℕ × ℕ) := [(113,3465326),(224,3465332),(337,3465340),(465,3465348),(590,3465355),(721,3465363),(848,3465371),(982,3465380),(1115,3465388),(1232,3465395),(1350,3465403),(1471,3465410),(1595,3465418),(1707,3465425),(1820,3465432),(1926,3465439),(2023,3465445),(2118,3465451),(2219,3465457),(2317,3465463),(2405,3465468),(2496,3465474),(2597,3465480),(2697,3465487),(2787,3465492),(2873,3465498),(2966,3465503),(3059,3465509),(3154,3465515),(3253,3465521),(3350,3465527),(3450,3465534),(3551,3465540),(3656,3465546),(3769,3465553),(3874,3465560),(3980,3465567),(4083,3465573),(4177,3465579),(4277,3465585),(4371,3465591),(4458,3465596),(4549,3465602),(4640,3465608),(4730,3465613),(4824,3465619),(4911,3465625),(4998,3465630),(5086,3465636),(5182,3465642),(5279,3465648),(5375,3465654),(5465,3465659),(5546,3465664),(5629,3465669),(5713,3465675),(5800,3465680),(5885,3465685),(5960,3465690),(6044,3465695),(6129,3465700),(6211,3465706),(6292,3465711),(6368,3465715),(6445,3465720),(6528,3465725),(6608,3465730),(6685,3465735),(6771,3465740),(6861,3465746),(6951,3465752),(7043,3465757),(7131,3465763),(7213,3465768),(7298,3465773),(7381,3465778),(7468,3465784),(7557,3465789),(7636,3465794),(7717,3465799),(7800,3465804),(7880,3465809),(7958,3465814),(8039,3465819),(8121,3465824),(8204,3465830),(8292,3465835),(8382,3465841),(8471,3465846),(8564,3465852),(8657,3465858),(8746,3465863),(8844,3465869),(8945,3465876),(9046,3465882),(9154,3465889),(9257,3465895),(9365,3465902),(9478,3465909),(9589,3465916),(9699,3465923),(9811,3465930),(9931,3465937),(10043,3465944),(10153,3465951),(10273,3465958),(10391,3465966),(10512,3465973),(10633,3465981),(10758,3465988),(10880,3465996),(11003,3466004),(11121,3466011),(11242,3466019),(11368,3466026),(11500,3466035),(11640,3466043),(11779,3466052),(11921,3466061),(12059,3466069),(12203,3466078),(12356,3466088),(12507,3466097),(12665,3466107),(12818,3466116),(12972,3466126),(13122,3466135),(13257,3466144),(13386,3466152),(13516,3466160),(13645,3466168),(13779,3466176),(13916,3466185),(14043,3466193),(14168,3466200),(14304,3466209),(14448,3466218),(14595,3466227),(14745,3466236),(14885,3466245),(15018,3466253),(15152,3466261),(15287,3466270),(15424,3466278),(15560,3466287),(15695,3466295),(15831,3466304),(15964,3466312),(16088,3466320),(16216,3466327),(16344,3466335),(16467,3466343),(16588,3466351),(16699,3466357),(16819,3466365),(16924,3466371),(17033,3466378),(17146,3466385),(17265,3466393),(17380,3466400),(17491,3466407),(17603,3466414),(17718,3466421),(17828,3466427),(17945,3466435),(18055,3466442),(18167,3466448),(18280,3466455),(18388,3466462),(18499,3466469),(18614,3466476),(18736,3466484),(18864,3466492),(18994,3466500),(19121,3466508),(19245,3466515),(19368,3466523),(19479,3466530),(19588,3466537),(19696,3466543),(19804,3466550),(19917,3466557),(20027,3466564),(20143,3466571),(20269,3466579),(20390,3466586),(20516,3466594),(20637,3466602),(20751,3466609),(20868,3466616),(20992,3466624),(21119,3466631),(21229,3466638),(21337,3466645),(21438,3466651),(21536,3466657),(21635,3466663),(21734,3466670),(21829,3466675),(21926,3466681),(22021,3466687),(22118,3466693),(22222,3466700),(22321,3466706),(22422,3466712),(22537,3466719),(22654,3466727),(22771,3466734),(22888,3466741),(23008,3466748),(23125,3466756),(23244,3466763),(23368,3466771),(23494,3466779),(23607,3466786),(23710,3466792),(23819,3466799),(23930,3466806),(24052,3466813),(24173,3466821),(24301,3466829),(24414,3466836),(24529,3466843),(24639,3466849),(24752,3466856),(24873,3466864),(25003,3466872),(25137,3466880),(25273,3466889),(25410,3466897),(25552,3466906),(25698,3466915),(25841,3466924),(25981,3466932),(26119,3466941),(26273,3466951),(26429,3466960),(26591,3466970),(26751,3466980),(26913,3466990),(27064,3466999),(27215,3467009),(27360,3467018),(27507,3467027),(27656,3467036),(27810,3467046),(27954,3467054),(28104,3467064),(28247,3467073),(28389,3467081),(28537,3467090),(28681,3467099),(28819,3467108),(28949,3467116),(29088,3467125),(29220,3467133),(29361,3467141),(29491,3467149),(29616,3467157),(29734,3467164),(29852,3467172),(29965,3467179),(30065,3467185),(30169,3467191)]
set_option maxRecDepth 100000 in
def cp57 : List (ℕ × ℕ) := [(30272,3467198),(30371,3467204),(30469,3467210),(30568,3467216),(30670,3467222),(30774,3467229),(30875,3467235),(30980,3467241),(31081,3467248),(31171,3467253),(31267,3467259),(31371,3467266),(31470,3467272),(31567,3467278),(31662,3467284),(31756,3467289),(31855,3467295),(31953,3467301),(32048,3467307),(32143,3467313),(32228,3467318),(32311,3467324),(32400,3467329),(32496,3467335),(32591,3467341),(32692,3467347),(32786,3467353),(32879,3467359),(32966,3467364),(33043,3467369),(33117,3467373),(33195,3467378),(33271,3467383),(33345,3467387),(33414,3467392),(33485,3467396),(33556,3467400),(33623,3467405),(33695,3467409),(33777,3467414),(33867,3467420),(33965,3467426),(34070,3467432),(34172,3467438),(34276,3467445),(34378,3467451),(34488,3467458),(34603,3467465),(34721,3467472),(34836,3467479),(34954,3467487),(35076,3467494),(35193,3467501),(35301,3467508),(35404,3467514),(35514,3467521),(35626,3467528),(35735,3467535),(35839,3467541),(35946,3467548),(36056,3467555),(36158,3467561),(36268,3467568),(36368,3467574),(36462,3467580),(36551,3467585),(36641,3467591),(36735,3467596),(36834,3467603),(36943,3467609),(37057,3467616),(37157,3467622),(37263,3467629),(37377,3467636),(37481,3467642),(37582,3467649),(37685,3467655),(37786,3467661),(37886,3467667),(37991,3467674),(38102,3467681),(38214,3467688),(38329,3467695),(38441,3467702),(38549,3467708),(38669,3467716),(38788,3467723),(38908,3467730),(39027,3467738),(39136,3467744),(39242,3467751),(39345,3467757),(39455,3467764),(39566,3467771),(39689,3467778),(39802,3467785),(39920,3467793),(40039,3467800),(40160,3467807),(40281,3467815),(40409,3467823),(40532,3467830),(40648,3467838),(40768,3467845),(40886,3467852),(41008,3467860),(41116,3467866),(41225,3467873),(41323,3467879),(41421,3467885),(41519,3467891),(41625,3467898),(41731,3467904),(41838,3467911),(41944,3467917),(42051,3467924),(42159,3467931),(42273,3467938),(42398,3467945),(42514,3467952),(42630,3467959),(42753,3467967),(42871,3467974),(42989,3467982),(43104,3467989),(43223,3467996),(43331,3468003),(43450,3468010),(43559,3468017),(43664,3468023),(43761,3468029),(43864,3468035),(43969,3468042),(44076,3468048),(44172,3468054),(44285,3468061),(44385,3468067),(44490,3468074),(44599,3468081),(44704,3468087),(44811,3468094),(44915,3468100),(45012,3468106),(45111,3468112),(45215,3468118),(45318,3468125),(45423,3468131),(45521,3468137),(45623,3468144),(45725,3468150),(45823,3468156),(45931,3468162),(46030,3468169),(46121,3468174),(46211,3468180),(46301,3468185),(46390,3468191),(46485,3468197),(46573,3468202),(46660,3468207),(46751,3468213),(46847,3468219),(46930,3468224),(47017,3468229),(47104,3468235),(47184,3468239),(47264,3468244),(47338,3468249),(47410,3468253),(47484,3468258),(47555,3468262),(47628,3468267),(47694,3468271),(47760,3468275),(47829,3468279),(47902,3468284),(47975,3468288),(48053,3468293),(48124,3468297),(48197,3468302),(48270,3468306),(48342,3468311),(48416,3468315),(48498,3468320),(48576,3468325),(48662,3468330),(48748,3468336),(48838,3468341),(48926,3468346),(49013,3468352),(49098,3468357),(49182,3468362),(49268,3468367),(49351,3468373),(49432,3468378),(49504,3468382),(49579,3468387),(49645,3468391),(49716,3468395),(49789,3468399),(49864,3468404),(49936,3468408),(50012,3468413),(50091,3468418),(50174,3468423),(50253,3468428),(50325,3468432),(50407,3468437),(50492,3468443),(50577,3468448),(50667,3468453),(50752,3468459),(50841,3468464),(50932,3468470),(51025,3468475),(51117,3468481),(51210,3468487),(51296,3468492),(51387,3468497),(51477,3468503),(51572,3468509),(51658,3468514),(51751,3468520),(51842,3468525),(51932,3468531),(52021,3468536),(52110,3468542),(52202,3468547),(52294,3468553),(52389,3468559),(52482,3468565),(52576,3468570),(52675,3468576),(52768,3468582),(52855,3468588),(52949,3468593),(53037,3468599),(53122,3468604),(53202,3468609),(53283,3468614),(53358,3468618),(53433,3468623),(53507,3468627),(53577,3468632),(53654,3468636),(53740,3468642),(53820,3468647),(53898,3468651),(53986,3468657),(54078,3468662),(54169,3468668),(54259,3468674),(54351,3468679),(54448,3468685),(54545,3468691),(54644,3468697),(54743,3468703),(54838,3468709),(54926,3468714),(55008,3468719),(55092,3468725),(55176,3468730),(55250,3468734),(55319,3468739)]
set_option maxRecDepth 100000 in
def cp58 : List (ℕ × ℕ) := [(55386,3468743),(55449,3468746),(55511,3468750),(55581,3468755),(55646,3468759),(55718,3468763),(55787,3468767),(55857,3468771),(55926,3468776),(55999,3468780),(56073,3468785),(56146,3468789),(56223,3468794),(56304,3468799),(56392,3468804),(56479,3468810),(56571,3468815),(56654,3468820),(56733,3468825),(56815,3468830),(56903,3468836),(57000,3468841),(57094,3468847),(57193,3468853),(57297,3468860),(57393,3468866),(57478,3468871),(57568,3468876),(57654,3468882),(57740,3468887),(57825,3468892),(57908,3468897),(57984,3468902),(58062,3468907),(58140,3468911),(58224,3468916),(58310,3468922),(58393,3468927),(58480,3468932),(58577,3468938),(58675,3468944),(58774,3468950),(58881,3468957),(58985,3468963),(59090,3468969),(59200,3468976),(59308,3468983),(59413,3468989),(59514,3468995),(59619,3469002),(59727,3469008),(59837,3469015),(59949,3469022),(60052,3469028),(60161,3469035),(60267,3469041),(60373,3469048),(60482,3469055),(60597,3469062),(60714,3469069),(60832,3469076),(60951,3469083),(61066,3469090),(61170,3469097),(61275,3469103),(61383,3469110),(61484,3469116),(61583,3469122),(61696,3469129),(61807,3469136),(61915,3469142),(62023,3469149),(62129,3469155),(62238,3469162),(62345,3469169),(62445,3469175),(62551,3469181),(62656,3469188),(62766,3469194),(62889,3469202),(63010,3469209),(63138,3469217),(63270,3469225),(63395,3469233),(63524,3469241),(63650,3469248),(63774,3469256),(63902,3469264),(64037,3469272),(64175,3469280),(64307,3469288),(64430,3469296),(64539,3469303),(64648,3469309),(64762,3469316),(64866,3469323),(64976,3469329),(65087,3469336),(65202,3469343),(65326,3469351),(65437,3469357),(65536,3469363)]
set_option maxRecDepth 100000 in
def cp59 : List (ℕ × ℕ) := [(129,3469371),(257,3469379),(383,3469387),(508,3469394),(638,3469402),(767,3469410),(906,3469419),(1030,3469426),(1160,3469434),(1286,3469442),(1412,3469450),(1532,3469457),(1648,3469464),(1765,3469471),(1885,3469479),(1995,3469485),(2110,3469492),(2224,3469499),(2334,3469506),(2454,3469513),(2563,3469520),(2670,3469526),(2774,3469533),(2876,3469539),(2974,3469545),(3069,3469551),(3157,3469556),(3239,3469561),(3317,3469566),(3394,3469571),(3468,3469575),(3542,3469580),(3619,3469584),(3695,3469589),(3772,3469594),(3851,3469598),(3920,3469603),(3984,3469607),(4049,3469611),(4117,3469615),(4179,3469618),(4245,3469623),(4308,3469626),(4365,3469630),(4424,3469633),(4487,3469637),(4549,3469641),(4606,3469645),(4658,3469648),(4711,3469651),(4760,3469654),(4808,3469657),(4861,3469660),(4907,3469663),(4945,3469665),(4990,3469668),(5039,3469671),(5084,3469674),(5135,3469677),(5191,3469680),(5247,3469684),(5300,3469687),(5350,3469690),(5404,3469693),(5458,3469696),(5515,3469700),(5568,3469703),(5619,3469706),(5672,3469710),(5726,3469713),(5771,3469716),(5813,3469718),(5861,3469721),(5910,3469724),(5952,3469727),(5995,3469729),(6038,3469732),(6077,3469734),(6124,3469737),(6168,3469740),(6210,3469742),(6250,3469745),(6290,3469747),(6334,3469750),(6383,3469753),(6426,3469755),(6472,3469758),(6517,3469761),(6561,3469764),(6610,3469767),(6658,3469770),(6710,3469773),(6762,3469776),(6813,3469779),(6861,3469782),(6915,3469785),(6971,3469789),(7025,3469792),(7079,3469795),(7128,3469798),(7181,3469801),(7235,3469805),(7287,3469808),(7345,3469811),(7400,3469815),(7459,3469818),(7527,3469823),(7585,3469826),(7640,3469829),(7695,3469833),(7741,3469836),(7783,3469838),(7829,3469841),(7875,3469844),(7914,3469846),(7953,3469849),(7989,3469851),(8021,3469853),(8050,3469854),(8087,3469857),(8125,3469859),(8161,3469861),(8207,3469864),(8254,3469867),(8302,3469870),(8349,3469873),(8398,3469876),(8448,3469879),(8495,3469882),(8545,3469885),(8600,3469888),(8651,3469891),(8700,3469894),(8750,3469897),(8801,3469900),(8852,3469903),(8908,3469907),(8960,3469910),(9012,3469913),(9065,3469916),(9117,3469919),(9165,3469922),(9211,3469925),(9258,3469928),(9313,3469931),(9368,3469935),(9426,3469938),(9491,3469942),(9558,3469946),(9630,3469951),(9702,3469955),(9772,3469959),(9846,3469964),(9920,3469968),(9999,3469973),(10071,3469977),(10144,3469982),(10215,3469986),(10283,3469990),(10355,3469995),(10423,3469999),(10492,3470003),(10558,3470007),(10628,3470011),(10692,3470015),(10750,3470019),(10801,3470022),(10853,3470025),(10909,3470028),(10965,3470032),(11018,3470035),(11080,3470039),(11139,3470042),(11198,3470046),(11265,3470050),(11330,3470054),(11388,3470058),(11444,3470061),(11500,3470064),(11551,3470068),(11609,3470071),(11668,3470075),(11724,3470078),(11773,3470081),(11822,3470084),(11878,3470087),(11932,3470091),(11989,3470094),(12042,3470097),(12099,3470101),(12161,3470105),(12222,3470108),(12279,3470112),(12337,3470115),(12397,3470119),(12458,3470123),(12520,3470126),(12580,3470130),(12634,3470133),(12685,3470137),(12729,3470139),(12775,3470142),(12826,3470145),(12877,3470148),(12920,3470151),(12959,3470153),(12994,3470155),(13030,3470157),(13065,3470160),(13102,3470162),(13137,3470164),(13177,3470166),(13219,3470169),(13261,3470172),(13298,3470174),(13338,3470176),(13385,3470179),(13429,3470182),(13481,3470185),(13538,3470188),(13594,3470192),(13645,3470195),(13696,3470198),(13741,3470201),(13782,3470203),(13822,3470206),(13861,3470208),(13905,3470211),(13947,3470213),(13990,3470216),(14036,3470219),(14088,3470222),(14142,3470225),(14194,3470228),(14238,3470231),(14286,3470234),(14337,3470237),(14391,3470240),(14448,3470244),(14510,3470247),(14569,3470251),(14624,3470254),(14681,3470258),(14741,3470262),(14799,3470265),(14850,3470268),(14905,3470271),(14964,3470275),(15019,3470278),(15079,3470282),(15141,3470286),(15210,3470290),(15278,3470294),(15351,3470299),(15423,3470303),(15503,3470308),(15574,3470312),(15654,3470317),(15733,3470322),(15814,3470327),(15898,3470332),(15987,3470337),(16079,3470343),(16165,3470348)]
set_option maxRecDepth 100000 in
def cp60 : List (ℕ × ℕ) := [(16247,3470353),(16331,3470358),(16406,3470363),(16482,3470367),(16562,3470372),(16637,3470377),(16717,3470382),(16796,3470386),(16870,3470391),(16934,3470395),(17006,3470399),(17067,3470403),(17130,3470407),(17195,3470411),(17262,3470415),(17328,3470419),(17401,3470423),(17478,3470428),(17553,3470432),(17628,3470437),(17704,3470442),(17774,3470446),(17837,3470450),(17902,3470454),(17960,3470457),(18024,3470461),(18083,3470465),(18134,3470468),(18181,3470470),(18233,3470474),(18290,3470477),(18348,3470481),(18404,3470484),(18461,3470487),(18524,3470491),(18583,3470495),(18643,3470499),(18709,3470503),(18783,3470507),(18858,3470512),(18937,3470516),(19016,3470521),(19093,3470526),(19174,3470531),(19257,3470536),(19343,3470541),(19428,3470546),(19512,3470551),(19595,3470556),(19680,3470561),(19761,3470566),(19822,3470570),(19888,3470574),(19958,3470578),(20024,3470582),(20097,3470587),(20168,3470591),(20238,3470595),(20309,3470600),(20389,3470604),(20476,3470610),(20560,3470615),(20648,3470620),(20730,3470625),(20815,3470630),(20905,3470636),(20995,3470641),(21085,3470647),(21167,3470652),(21244,3470656),(21317,3470661),(21392,3470665),(21467,3470670),(21536,3470674),(21599,3470678),(21662,3470682),(21730,3470686),(21804,3470690),(21879,3470695),(21951,3470699),(22021,3470703),(22091,3470708),(22162,3470712),(22237,3470717),(22306,3470721),(22369,3470725),(22438,3470729),(22509,3470733),(22580,3470737),(22648,3470741),(22719,3470746),(22792,3470750),(22856,3470754),(22918,3470758),(22980,3470762),(23046,3470766),(23111,3470770),(23173,3470773),(23231,3470777),(23287,3470780),(23340,3470783),(23390,3470786),(23443,3470790),(23492,3470793),(23543,3470796),(23593,3470799),(23645,3470802),(23696,3470805),(23746,3470808),(23798,3470811),(23849,3470814),(23900,3470817),(23952,3470820),(24003,3470824),(24058,3470827),(24125,3470831),(24189,3470835),(24254,3470839),(24311,3470842),(24366,3470846),(24423,3470849),(24484,3470853),(24546,3470856),(24595,3470859),(24651,3470863),(24706,3470866),(24760,3470869),(24814,3470873),(24872,3470876),(24932,3470880),(24982,3470883),(25036,3470886),(25096,3470890),(25160,3470894),(25220,3470897),(25272,3470900),(25324,3470904),(25377,3470907),(25437,3470910),(25496,3470914),(25551,3470917),(25604,3470921),(25654,3470924),(25703,3470927),(25752,3470930),(25804,3470933),(25859,3470936),(25913,3470939),(25968,3470943),(26022,3470946),(26073,3470949),(26124,3470952),(26168,3470955),(26220,3470958),(26271,3470961),(26323,3470964),(26377,3470967),(26425,3470970),(26476,3470973),(26526,3470976),(26575,3470979),(26621,3470982),(26666,3470985),(26706,3470987),(26741,3470989),(26772,3470991),(26802,3470993),(26837,3470995),(26866,3470997),(26895,3470999),(26926,3471001),(26954,3471002),(26983,3471004),(27012,3471006),(27040,3471008),(27065,3471009),(27091,3471011),(27117,3471012),(27146,3471014),(27168,3471015),(27187,3471016),(27204,3471017),(27221,3471018),(27239,3471020),(27257,3471021),(27274,3471022),(27293,3471023),(27311,3471024),(27332,3471025),(27355,3471027),(27384,3471028),(27413,3471030),(27444,3471032),(27472,3471034),(27504,3471036),(27528,3471037),(27557,3471039),(27582,3471040),(27608,3471042),(27638,3471044),(27666,3471045),(27695,3471047),(27729,3471049),(27765,3471051),(27801,3471054),(27836,3471056),(27868,3471058),(27902,3471060),(27938,3471062),(27972,3471064),(28002,3471066),(28031,3471068),(28067,3471070),(28101,3471072),(28133,3471074),(28166,3471076),(28198,3471078),(28236,3471080),(28275,3471082),(28315,3471085),(28352,3471087),(28388,3471089),(28426,3471091),(28463,3471094),(28503,3471096),(28538,3471098),(28574,3471100),(28615,3471103),(28655,3471105),(28694,3471108),(28737,3471110),(28778,3471113),(28815,3471115),(28854,3471117),(28895,3471120),(28935,3471122),(28980,3471125),(29026,3471128),(29076,3471131),(29122,3471134),(29165,3471136),(29204,3471138),(29244,3471141),(29279,3471143),(29311,3471145),(29342,3471147),(29369,3471148),(29395,3471150),(29422,3471152),(29445,3471153),(29473,3471155),(29499,3471156),(29524,3471158),(29545,3471159),(29565,3471160),(29587,3471162),(29609,3471163),(29634,3471164),(29662,3471166),(29685,3471168),(29710,3471169),(29734,3471171),(29760,3471172),(29783,3471174)]
set_option maxRecDepth 100000 in
def cp61 : List (ℕ × ℕ) := [(29803,3471175),(29824,3471176),(29841,3471177),(29855,3471178),(29869,3471179),(29881,3471179),(29895,3471180),(29911,3471181),(29924,3471182),(29938,3471183),(29951,3471184),(29962,3471184),(29972,3471185),(29984,3471186),(29994,3471186),(30004,3471187),(30014,3471187),(30021,3471188),(30029,3471188),(30040,3471189),(30055,3471190),(30071,3471191),(30081,3471192),(30092,3471192),(30105,3471193),(30118,3471194),(30131,3471195),(30145,3471195),(30159,3471196),(30175,3471197),(30192,3471198),(30207,3471199),(30221,3471200),(30234,3471201),(30249,3471202),(30265,3471203),(30276,3471203),(30288,3471204),(30300,3471205),(30312,3471206),(30322,3471206),(30337,3471207),(30355,3471208),(30374,3471209),(30392,3471210),(30410,3471211),(30431,3471213),(30453,3471214),(30476,3471215),(30501,3471217),(30532,3471219),(30568,3471221),(30602,3471223),(30639,3471225),(30672,3471227),(30711,3471230),(30751,3471232),(30792,3471235),(30829,3471237),(30864,3471239),(30896,3471241),(30931,3471243),(30967,3471245),(31000,3471247),(31032,3471249),(31067,3471251),(31100,3471253),(31139,3471256),(31175,3471258),(31216,3471260),(31253,3471262),(31290,3471265),(31323,3471267),(31356,3471269),(31389,3471271),(31421,3471273),(31454,3471275),(31489,3471277),(31526,3471279),(31560,3471281),(31595,3471283),(31626,3471285),(31655,3471287),(31685,3471289),(31712,3471290),(31745,3471292),(31776,3471294),(31800,3471295),(31827,3471297),(31862,3471299),(31894,3471301),(31924,3471303),(31955,3471305),(31983,3471307),(32009,3471308),(32035,3471310),(32061,3471311),(32085,3471313),(32110,3471314),(32138,3471316),(32164,3471317),(32192,3471319),(32221,3471321),(32251,3471323),(32277,3471324),(32304,3471326),(32336,3471328),(32371,3471330),(32399,3471332),(32429,3471333),(32461,3471335),(32495,3471337),(32532,3471340),(32565,3471342),(32598,3471344),(32632,3471346),(32666,3471348),(32701,3471350),(32736,3471352),(32771,3471354),(32805,3471356),(32842,3471358),(32879,3471361),(32916,3471363),(32953,3471365),(32986,3471367),(33020,3471369),(33058,3471371),(33101,3471374),(33147,3471377),(33196,3471380),(33241,3471383),(33281,3471385),(33321,3471387),(33371,3471390),(33423,3471394),(33475,3471397),(33523,3471400),(33582,3471403),(33638,3471407),(33696,3471410),(33751,3471413),(33803,3471416),(33860,3471420),(33924,3471424),(33989,3471428),(34054,3471432),(34114,3471435),(34172,3471439),(34235,3471443),(34300,3471447),(34364,3471450),(34426,3471454),(34487,3471458),(34555,3471462),(34621,3471466),(34685,3471470),(34750,3471474),(34817,3471478),(34878,3471481),(34939,3471485),(34992,3471488),(35046,3471492),(35096,3471495),(35142,3471497),(35189,3471500),(35232,3471503),(35278,3471506),(35327,3471509),(35379,3471512),(35432,3471515),(35485,3471518),(35540,3471521),(35599,3471525),(35657,3471528),(35715,3471532),(35767,3471535),(35823,3471538),(35878,3471542),(35924,3471545),(35970,3471547),(36013,3471550),(36062,3471553),(36108,3471556),(36152,3471558),(36198,3471561),(36240,3471564),(36283,3471566),(36330,3471569),(36374,3471572),(36420,3471575),(36465,3471577),(36511,3471580),(36559,3471583),(36603,3471586),(36644,3471588),(36682,3471590),(36721,3471593),(36764,3471595),(36808,3471598),(36855,3471601),(36906,3471604),(36959,3471607),(37010,3471610),(37059,3471613),(37106,3471616),(37152,3471619),(37198,3471621),(37238,3471624),(37284,3471627),(37326,3471629),(37372,3471632),(37417,3471635),(37466,3471638),(37516,3471641),(37572,3471644),(37638,3471648),(37708,3471652),(37781,3471657),(37854,3471661),(37931,3471666),(38011,3471671),(38089,3471675),(38165,3471680),(38240,3471684),(38313,3471689),(38387,3471693),(38458,3471697),(38531,3471702),(38608,3471707),(38682,3471711),(38760,3471716),(38848,3471721),(38939,3471726),(39025,3471732),(39115,3471737),(39205,3471743),(39297,3471748),(39389,3471754),(39480,3471759),(39575,3471765),(39660,3471770),(39749,3471775),(39849,3471781),(39951,3471788),(40047,3471793),(40145,3471799),(40255,3471806),(40362,3471812),(40470,3471819),(40577,3471825),(40680,3471831),(40778,3471837),(40866,3471843),(40950,3471848),(41040,3471853),(41129,3471859),(41211,3471863),(41284,3471868),(41357,3471872),(41428,3471877),(41500,3471881),(41585,3471886),(41661,3471891)]
set_option maxRecDepth 100000 in
def cp62 : List (ℕ × ℕ) := [(41732,3471895),(41807,3471899),(41885,3471904),(41967,3471909),(42057,3471914),(42151,3471920),(42247,3471926),(42338,3471931),(42425,3471937),(42509,3471942),(42597,3471947),(42683,3471952),(42766,3471957),(42842,3471962),(42909,3471966),(42974,3471970),(43036,3471973),(43094,3471977),(43157,3471981),(43225,3471985),(43294,3471989),(43358,3471993),(43425,3471997),(43493,3472001),(43563,3472005),(43637,3472010),(43714,3472014),(43790,3472019),(43870,3472024),(43948,3472028),(44019,3472033),(44090,3472037),(44167,3472042),(44246,3472046),(44327,3472051),(44410,3472056),(44494,3472061),(44572,3472066),(44644,3472070),(44724,3472075),(44806,3472080),(44895,3472085),(44979,3472090),(45060,3472095),(45138,3472100),(45220,3472105),(45302,3472110),(45387,3472115),(45469,3472120),(45550,3472125),(45621,3472129),(45689,3472133),(45753,3472137),(45819,3472141),(45884,3472145),(45951,3472149),(46020,3472153),(46089,3472157),(46164,3472162),(46233,3472166),(46305,3472170),(46383,3472175),(46460,3472180),(46541,3472184),(46627,3472190),(46713,3472195),(46797,3472200),(46871,3472204),(46941,3472208),(47003,3472212),(47072,3472216),(47151,3472221),(47232,3472226),(47317,3472231),(47399,3472236),(47475,3472241),(47548,3472245),(47616,3472249),(47693,3472254),(47770,3472258),(47834,3472262),(47893,3472266),(47946,3472269),(47998,3472272),(48056,3472276),(48116,3472279),(48174,3472283),(48236,3472286),(48296,3472290),(48352,3472293),(48411,3472297),(48470,3472300),(48530,3472304),(48590,3472308),(48654,3472311),(48721,3472316),(48787,3472319),(48847,3472323),(48908,3472327),(48970,3472330),(49033,3472334),(49082,3472337),(49140,3472341),(49194,3472344),(49251,3472347),(49314,3472351),(49372,3472355),(49428,3472358),(49492,3472362),(49562,3472366),(49628,3472370),(49693,3472374),(49759,3472378),(49823,3472382),(49890,3472386),(49950,3472389),(50009,3472393),(50065,3472396),(50129,3472400),(50190,3472404),(50242,3472407),(50301,3472410),(50355,3472414),(50415,3472417),(50479,3472421),(50538,3472425),(50597,3472428),(50656,3472432),(50713,3472435),(50771,3472439),(50833,3472442),(50891,3472446),(50949,3472449),(51013,3472453),(51067,3472456),(51124,3472460),(51177,3472463),(51234,3472467),(51291,3472470),(51350,3472473),(51409,3472477),(51470,3472481),(51533,3472484),(51594,3472488),(51652,3472492),(51709,3472495),(51761,3472498),(51809,3472501),(51856,3472504),(51903,3472507),(51946,3472509),(51996,3472512),(52050,3472516),(52105,3472519),(52162,3472522),(52225,3472526),(52285,3472530),(52345,3472533),(52409,3472537),(52471,3472541),(52533,3472545),(52599,3472549),(52665,3472552),(52730,3472556),(52789,3472560),(52854,3472564),(52920,3472568),(52980,3472571),(53039,3472575),(53103,3472579),(53166,3472583),(53232,3472587),(53299,3472591),(53360,3472594),(53417,3472598),(53478,3472601),(53543,3472605),(53615,3472610),(53692,3472614),(53775,3472619),(53864,3472624),(53946,3472629),(54031,3472634),(54113,3472639),(54192,3472644),(54271,3472649),(54340,3472653),(54410,3472657),(54483,3472662),(54560,3472666),(54635,3472671),(54714,3472675),(54795,3472680),(54873,3472685),(54950,3472690),(55032,3472695),(55105,3472699),(55177,3472703),(55254,3472708),(55330,3472712),(55400,3472717),(55469,3472721),(55540,3472725),(55603,3472729),(55662,3472732),(55722,3472736),(55779,3472739),(55837,3472743),(55894,3472746),(55947,3472749),(56003,3472753),(56050,3472756),(56105,3472759),(56158,3472762),(56208,3472765),(56254,3472768),(56301,3472771),(56352,3472774),(56410,3472777),(56465,3472780),(56523,3472784),(56579,3472787),(56639,3472791),(56704,3472795),(56772,3472799),(56843,3472803),(56917,3472808),(56989,3472812),(57063,3472816),(57137,3472821),(57211,3472825),(57281,3472829),(57345,3472833),(57418,3472838),(57489,3472842),(57560,3472846),(57624,3472850),(57689,3472854),(57761,3472858),(57836,3472863),(57906,3472867),(57976,3472871),(58043,3472875),(58113,3472879),(58180,3472883),(58250,3472888),(58323,3472892),(58400,3472897),(58472,3472901),(58537,3472905),(58598,3472908),(58660,3472912),(58728,3472916),(58804,3472921),(58871,3472925),(58942,3472929),(59008,3472933),(59073,3472937),(59133,3472940),(59194,3472944),(59255,3472948),(59316,3472951),(59380,3472955),(59447,3472959)]
set_option maxRecDepth 100000 in
def cp63 : List (ℕ × ℕ) := [(59511,3472963),(59574,3472967),(59639,3472971),(59706,3472975),(59778,3472979),(59848,3472983),(59919,3472988),(59994,3472992),(60069,3472997),(60144,3473001),(60213,3473005),(60282,3473009),(60346,3473013),(60402,3473016),(60454,3473020),(60511,3473023),(60566,3473026),(60616,3473029),(60663,3473032),(60714,3473035),(60763,3473038),(60809,3473041),(60862,3473044),(60917,3473047),(60972,3473051),(61030,3473054),(61083,3473057),(61140,3473061),(61196,3473064),(61254,3473067),(61309,3473071),(61367,3473074),(61429,3473078),(61491,3473082),(61554,3473085),(61626,3473090),(61696,3473094),(61764,3473098),(61833,3473102),(61901,3473106),(61968,3473110),(62031,3473114),(62089,3473117),(62144,3473121),(62205,3473124),(62271,3473128),(62336,3473132),(62402,3473136),(62471,3473140),(62533,3473144),(62604,3473148),(62676,3473153),(62745,3473157),(62814,3473161),(62884,3473165),(62949,3473169),(63010,3473173),(63074,3473176),(63133,3473180),(63198,3473184),(63266,3473188),(63331,3473192),(63395,3473196),(63460,3473200),(63531,3473204),(63604,3473208),(63677,3473213),(63750,3473217),(63827,3473222),(63907,3473226),(63992,3473231),(64074,3473236),(64157,3473241),(64244,3473246),(64340,3473252),(64439,3473258),(64541,3473264),(64650,3473271),(64759,3473277),(64872,3473284),(64986,3473291),(65095,3473297),(65206,3473304),(65320,3473311),(65428,3473317),(65536,3473324)]
set_option maxRecDepth 100000 in
def cp64 : List (ℕ × ℕ) := [(122,3473331),(238,3473338),(368,3473346),(488,3473353),(614,3473360),(736,3473368),(861,3473375),(984,3473383),(1112,3473390),(1237,3473398),(1365,3473405),(1497,3473413),(1630,3473421),(1763,3473429),(1902,3473437),(2037,3473446),(2176,3473454),(2323,3473463),(2478,3473472),(2632,3473481),(2783,3473490),(2938,3473499),(3086,3473508),(3243,3473518),(3403,3473527),(3555,3473536),(3714,3473546),(3876,3473555),(4036,3473565),(4202,3473575),(4367,3473585),(4538,3473595),(4701,3473605),(4860,3473614),(5026,3473624),(5199,3473634),(5369,3473645),(5537,3473655),(5696,3473664),(5841,3473673),(5976,3473681),(6118,3473689),(6265,3473698),(6419,3473707),(6557,3473715),(6704,3473724),(6847,3473733),(6997,3473742),(7143,3473750),(7290,3473759),(7436,3473768),(7580,3473776),(7721,3473785),(7862,3473793),(7994,3473801),(8127,3473809),(8266,3473817),(8408,3473826),(8545,3473834),(8688,3473843),(8822,3473851),(8952,3473858),(9077,3473866),(9201,3473873),(9324,3473880),(9450,3473888),(9580,3473896),(9715,3473904),(9844,3473911),(9969,3473919),(10098,3473927),(10220,3473934),(10347,3473941),(10469,3473949),(10599,3473956),(10725,3473964),(10864,3473972),(11004,3473981),(11144,3473989),(11282,3473997),(11420,3474005),(11557,3474014),(11699,3474022),(11844,3474031),(11991,3474039),(12140,3474048),(12297,3474058),(12439,3474066),(12585,3474075),(12738,3474084),(12885,3474093),(13032,3474101),(13173,3474110),(13311,3474118),(13441,3474126),(13573,3474134),(13703,3474141),(13837,3474149),(13976,3474158),(14115,3474166),(14256,3474174),(14397,3474183),(14540,3474191),(14681,3474200),(14824,3474208),(14965,3474217),(15111,3474225),(15265,3474234),(15406,3474243),(15547,3474251),(15691,3474260),(15822,3474268),(15948,3474275),(16077,3474283),(16212,3474291),(16350,3474299),(16484,3474307),(16608,3474314),(16717,3474321),(16824,3474327),(16935,3474334),(17049,3474341),(17177,3474348),(17301,3474356),(17425,3474363),(17552,3474370),(17684,3474378),(17818,3474386),(17956,3474394),(18090,3474402),(18220,3474410),(18354,3474418),(18493,3474426),(18633,3474435),(18784,3474444),(18940,3474453),(19091,3474462),(19255,3474472),(19420,3474481),(19573,3474491),(19724,3474500),(19877,3474509),(20036,3474518),(20190,3474527),(20353,3474537),(20523,3474547),(20704,3474558),(20881,3474568),(21061,3474579),(21235,3474589),(21404,3474599),(21584,3474610),(21754,3474620),(21932,3474631),(22118,3474642),(22305,3474653),(22491,3474664),(22678,3474675),(22860,3474686),(23050,3474697),(23248,3474709),(23444,3474721),(23625,3474731),(23801,3474742),(23976,3474752),(24165,3474763),(24343,3474774),(24516,3474784),(24688,3474794),(24866,3474805),(25038,3474815),(25204,3474825),(25361,3474834),(25522,3474844),(25684,3474853),(25839,3474863),(25996,3474872),(26151,3474881),(26310,3474891),(26466,3474900),(26627,3474909),(26786,3474919),(26937,3474928),(27088,3474937),(27244,3474946),(27396,3474955),(27552,3474964),(27708,3474973),(27861,3474983),(28017,3474992),(28167,3475001),(28311,3475009),(28452,3475018),(28585,3475025),(28720,3475033),(28853,3475041),(28984,3475049),(29115,3475057),(29254,3475065),(29377,3475072),(29499,3475080),(29622,3475087),(29741,3475094),(29875,3475102),(30008,3475110),(30132,3475117),(30251,3475124),(30369,3475131),(30482,3475138),(30597,3475145),(30725,3475152),(30850,3475160),(30973,3475167),(31094,3475174),(31221,3475182),(31349,3475189),(31465,3475196),(31581,3475203),(31703,3475210),(31836,3475218),(31973,3475226),(32109,3475234),(32234,3475242),(32371,3475250),(32501,3475257),(32634,3475265),(32775,3475274),(32914,3475282),(33060,3475290),(33202,3475299),(33346,3475307),(33500,3475316),(33660,3475326),(33814,3475335),(33965,3475344),(34117,3475353),(34270,3475362),(34432,3475372),(34589,3475381),(34751,3475391),(34918,3475400),(35080,3475410),(35239,3475419),(35408,3475429),(35567,3475439),(35724,3475448),(35887,3475458),(36046,3475467),(36202,3475476),(36354,3475485),(36517,3475495),(36680,3475505),(36846,3475514),(37032,3475525),(37225,3475537),(37408,3475548),(37596,3475559),(37791,3475570),(37975,3475581),(38167,3475592),(38350,3475603),(38518,3475613),(38689,3475623),(38852,3475633)]
set_option maxRecDepth 100000 in
def cp65 : List (ℕ × ℕ) := [(39024,3475643),(39197,3475653),(39365,3475663),(39534,3475673),(39694,3475683),(39847,3475692),(40001,3475701),(40151,3475710),(40309,3475719),(40455,3475728),(40599,3475736),(40746,3475745),(40892,3475753),(41041,3475762),(41189,3475771),(41330,3475779),(41482,3475788),(41637,3475797),(41797,3475807),(41949,3475816),(42108,3475825),(42260,3475834),(42406,3475843),(42556,3475852),(42698,3475860),(42837,3475868),(42973,3475876),(43114,3475885),(43266,3475894),(43429,3475903),(43601,3475913),(43770,3475923),(43941,3475933),(44114,3475944),(44271,3475953),(44427,3475962),(44579,3475971),(44714,3475979),(44855,3475987),(44993,3475995),(45121,3476003),(45236,3476010),(45350,3476016),(45459,3476023),(45572,3476029),(45689,3476036),(45807,3476043),(45921,3476050),(46026,3476056),(46134,3476063),(46247,3476069),(46361,3476076),(46481,3476083),(46604,3476090),(46727,3476098),(46854,3476105),(46977,3476112),(47101,3476120),(47229,3476127),(47355,3476135),(47482,3476142),(47610,3476150),(47739,3476157),(47863,3476165),(47979,3476171),(48103,3476179),(48223,3476186),(48340,3476193),(48462,3476200),(48587,3476207),(48709,3476214),(48834,3476222),(48961,3476229),(49081,3476236),(49207,3476244),(49334,3476251),(49459,3476258),(49581,3476266),(49706,3476273),(49824,3476280),(49944,3476287),(50059,3476294),(50174,3476301),(50289,3476307),(50403,3476314),(50520,3476321),(50638,3476328),(50762,3476335),(50892,3476343),(51024,3476351),(51158,3476359),(51289,3476366),(51424,3476374),(51560,3476382),(51697,3476390),(51840,3476399),(51991,3476408),(52143,3476416),(52291,3476425),(52434,3476434),(52580,3476442),(52727,3476451),(52871,3476459),(53005,3476467),(53130,3476475),(53259,3476482),(53392,3476490),(53530,3476498),(53661,3476506),(53789,3476513),(53911,3476520),(54032,3476528),(54146,3476534),(54267,3476541),(54396,3476549),(54529,3476557),(54662,3476565),(54789,3476572),(54909,3476579),(55021,3476586),(55128,3476592),(55233,3476598),(55325,3476604),(55419,3476609),(55517,3476615),(55619,3476621),(55713,3476626),(55813,3476632),(55909,3476638),(56006,3476644),(56114,3476650),(56220,3476656),(56325,3476662),(56434,3476669),(56549,3476675),(56657,3476682),(56766,3476688),(56883,3476695),(56999,3476702),(57118,3476709),(57235,3476716),(57354,3476723),(57466,3476729),(57579,3476736),(57702,3476743),(57830,3476751),(57948,3476758),(58064,3476764),(58194,3476772),(58322,3476780),(58450,3476787),(58588,3476795),(58728,3476803),(58874,3476812),(59023,3476821),(59171,3476829),(59329,3476839),(59473,3476847),(59627,3476856),(59774,3476865),(59920,3476873),(60074,3476882),(60231,3476892),(60383,3476901),(60531,3476909),(60683,3476918),(60837,3476927),(61008,3476937),(61175,3476947),(61343,3476957),(61516,3476967),(61689,3476977),(61862,3476987),(62028,3476997),(62196,3477007),(62362,3477017),(62517,3477026),(62663,3477034),(62802,3477042),(62943,3477051),(63095,3477060),(63257,3477069),(63418,3477079),(63572,3477088),(63727,3477097),(63877,3477106),(64027,3477114),(64179,3477123),(64327,3477132),(64487,3477141),(64647,3477151),(64812,3477160),(64978,3477170),(65149,3477180),(65319,3477190),(65491,3477200),(65536,3477203)]
set_option maxRecDepth 100000 in
def cp66 : List (ℕ × ℕ) := [(179,3477213),(361,3477224),(526,3477234),(684,3477243),(832,3477251),(978,3477260),(1129,3477269),(1288,3477278),(1443,3477287),(1602,3477297),(1764,3477306),(1931,3477316),(2084,3477325),(2239,3477334),(2378,3477342),(2516,3477350),(2646,3477358),(2784,3477366),(2923,3477374),(3065,3477382),(3205,3477390),(3335,3477398),(3467,3477406),(3601,3477414),(3737,3477422),(3880,3477430),(4016,3477438),(4150,3477446),(4303,3477455),(4459,3477464),(4611,3477473),(4767,3477482),(4929,3477491),(5100,3477501),(5263,3477511),(5419,3477520),(5578,3477529),(5747,3477539),(5929,3477550),(6117,3477561),(6287,3477571),(6464,3477581),(6641,3477591),(6810,3477601),(6982,3477611),(7149,3477621),(7323,3477631),(7500,3477642),(7685,3477652),(7871,3477663),(8045,3477673),(8220,3477684),(8393,3477694),(8560,3477704),(8729,3477713),(8900,3477723),(9074,3477734),(9241,3477743),(9409,3477753),(9591,3477764),(9763,3477774),(9922,3477783),(10091,3477793),(10257,3477803),(10407,3477811),(10558,3477820),(10709,3477829),(10858,3477838),(11008,3477847),(11167,3477856),(11321,3477865),(11466,3477873),(11610,3477882),(11753,3477890),(11904,3477899),(12045,3477907),(12179,3477915),(12303,3477922),(12423,3477929),(12544,3477936),(12659,3477943),(12762,3477949),(12865,3477955),(12962,3477961),(13066,3477967),(13165,3477972),(13259,3477978),(13353,3477983),(13446,3477989),(13540,3477994),(13639,3478000),(13736,3478006),(13837,3478012),(13948,3478018),(14060,3478025),(14182,3478032),(14307,3478039),(14429,3478046),(14554,3478053),(14681,3478061),(14809,3478068),(14937,3478076),(15056,3478083),(15185,3478090),(15314,3478098),(15435,3478105),(15557,3478112),(15683,3478119),(15809,3478127),(15931,3478134),(16053,3478141),(16175,3478148),(16299,3478155),(16428,3478163),(16555,3478170),(16682,3478178),(16802,3478185),(16924,3478192),(17041,3478198),(17160,3478205),(17276,3478212),(17398,3478219),(17516,3478226),(17628,3478233),(17735,3478239),(17842,3478245),(17951,3478252),(18062,3478258),(18178,3478265),(18290,3478271),(18402,3478278),(18511,3478284),(18619,3478290),(18729,3478297),(18849,3478304),(18972,3478311),(19091,3478318),(19211,3478325),(19335,3478332),(19452,3478339),(19574,3478346),(19700,3478353),(19828,3478361),(19955,3478368),(20077,3478375),(20198,3478382),(20319,3478389),(20440,3478396),(20556,3478403),(20671,3478410),(20786,3478417),(20897,3478423),(21023,3478430),(21148,3478438),(21281,3478445),(21422,3478454),(21560,3478462),(21704,3478470),(21858,3478479),(22018,3478488),(22166,3478497),(22310,3478505),(22469,3478515),(22641,3478525),(22819,3478535),(22995,3478545),(23169,3478555),(23342,3478565),(23520,3478576),(23689,3478586),(23873,3478596),(24066,3478607),(24265,3478619),(24455,3478630),(24658,3478642),(24862,3478654),(25071,3478666),(25285,3478678),(25506,3478691),(25718,3478703),(25921,3478715),(26121,3478727),(26332,3478739),(26540,3478751),(26752,3478764),(26961,3478776),(27160,3478787),(27354,3478799),(27555,3478810),(27765,3478822),(27970,3478834),(28186,3478847),(28383,3478858),(28570,3478869),(28769,3478881),(28967,3478892),(29159,3478903),(29349,3478914),(29543,3478926),(29735,3478937),(29924,3478948),(30124,3478959),(30325,3478971),(30528,3478983),(30738,3478995),(30938,3479007),(31135,3479018),(31329,3479029),(31522,3479041),(31712,3479052),(31907,3479063),(32118,3479075),(32321,3479087),(32516,3479098),(32713,3479110),(32917,3479121),(33136,3479134),(33357,3479147),(33586,3479160),(33811,3479173),(34036,3479186),(34248,3479199),(34449,3479210),(34659,3479222),(34867,3479235),(35077,3479247),(35275,3479258),(35471,3479270),(35657,3479280),(35852,3479292),(36065,3479304),(36278,3479316),(36503,3479329),(36736,3479343),(36987,3479357),(37231,3479371),(37466,3479385),(37703,3479399),(37944,3479413),(38180,3479426),(38410,3479440),(38636,3479453),(38865,3479466),(39090,3479479),(39307,3479492),(39516,3479504),(39716,3479515),(39908,3479526),(40107,3479538),(40310,3479550),(40501,3479561),(40680,3479571),(40860,3479582),(41050,3479593),(41245,3479604),(41435,3479615),(41624,3479626),(41808,3479636),(42005,3479648),(42198,3479659),(42380,3479669),(42553,3479679),(42732,3479690),(42904,3479700)]
set_option maxRecDepth 100000 in
def cp67 : List (ℕ × ℕ) := [(43073,3479710),(43240,3479719),(43414,3479729),(43574,3479738),(43735,3479748),(43904,3479758),(44073,3479767),(44230,3479776),(44384,3479785),(44535,3479794),(44683,3479803),(44828,3479811),(44985,3479820),(45141,3479829),(45292,3479838),(45449,3479847),(45606,3479856),(45766,3479865),(45927,3479874),(46081,3479883),(46239,3479892),(46409,3479902),(46577,3479912),(46756,3479922),(46924,3479932),(47101,3479942),(47258,3479951),(47421,3479961),(47586,3479970),(47755,3479980),(47929,3479990),(48096,3480000),(48265,3480009),(48438,3480019),(48616,3480030),(48803,3480041),(48978,3480051),(49146,3480060),(49320,3480070),(49490,3480080),(49657,3480090),(49815,3480099),(49978,3480108),(50148,3480118),(50319,3480128),(50492,3480138),(50660,3480148),(50832,3480158),(51002,3480167),(51170,3480177),(51342,3480187),(51520,3480197),(51708,3480208),(51888,3480218),(52072,3480229),(52261,3480240),(52447,3480251),(52621,3480261),(52789,3480270),(52958,3480280),(53131,3480290),(53307,3480300),(53482,3480310),(53657,3480320),(53836,3480331),(54029,3480342),(54233,3480354),(54425,3480365),(54624,3480376),(54822,3480388),(55013,3480399),(55203,3480410),(55392,3480420),(55565,3480430),(55732,3480440),(55904,3480450),(56089,3480461),(56281,3480472),(56474,3480483),(56675,3480494),(56881,3480506),(57088,3480518),(57301,3480530),(57511,3480542),(57722,3480555),(57929,3480566),(58144,3480579),(58355,3480591),(58565,3480603),(58790,3480616),(59013,3480629),(59229,3480641),(59439,3480653),(59653,3480666),(59865,3480678),(60087,3480691),(60304,3480703),(60517,3480715),(60724,3480727),(60949,3480740),(61162,3480752),(61384,3480765),(61609,3480778),(61822,3480790),(62020,3480802),(62223,3480813),(62424,3480825),(62618,3480836),(62815,3480847),(63006,3480858),(63198,3480869),(63391,3480881),(63580,3480891),(63768,3480902),(63950,3480913),(64137,3480923),(64329,3480934),(64512,3480945),(64684,3480955),(64842,3480964),(64995,3480973),(65138,3480981),(65276,3480989),(65419,3480997),(65536,3481004)]
set_option maxRecDepth 100000 in
def cp68 : List (ℕ × ℕ) := [(145,3481012),(295,3481021),(442,3481029),(592,3481038),(738,3481046),(880,3481054),(1030,3481063),(1175,3481071),(1326,3481080),(1480,3481089),(1639,3481098),(1805,3481107),(1966,3481117),(2122,3481126),(2278,3481135),(2436,3481144),(2597,3481153),(2751,3481162),(2902,3481170),(3053,3481179),(3207,3481188),(3359,3481197),(3507,3481205),(3645,3481213),(3783,3481221),(3927,3481229),(4054,3481236),(4186,3481244),(4316,3481251),(4447,3481259),(4572,3481266),(4700,3481273),(4817,3481280),(4937,3481287),(5059,3481294),(5171,3481300),(5277,3481307),(5384,3481313),(5482,3481318),(5579,3481324),(5673,3481329),(5765,3481335),(5851,3481339),(5941,3481345),(6032,3481350),(6129,3481355),(6224,3481361),(6315,3481366),(6401,3481371),(6491,3481376),(6585,3481382),(6677,3481387),(6766,3481392),(6861,3481397),(6963,3481403),(7062,3481409),(7159,3481414),(7265,3481420),(7372,3481427),(7489,3481433),(7613,3481440),(7728,3481447),(7854,3481454),(7975,3481461),(8097,3481468),(8234,3481476),(8380,3481484),(8531,3481493),(8675,3481501),(8821,3481510),(8960,3481518),(9110,3481526),(9261,3481535),(9415,3481544),(9562,3481552),(9713,3481561),(9868,3481570),(10010,3481578),(10154,3481586),(10291,3481594),(10431,3481602),(10574,3481610),(10709,3481618),(10837,3481625),(10961,3481632),(11078,3481639),(11190,3481645),(11305,3481652),(11424,3481659),(11555,3481666),(11688,3481674),(11830,3481682),(11966,3481690),(12101,3481697),(12236,3481705),(12370,3481713),(12497,3481720),(12616,3481727),(12740,3481734),(12877,3481742),(13011,3481749),(13135,3481756),(13255,3481763),(13379,3481770),(13494,3481777),(13613,3481784),(13722,3481790),(13832,3481796),(13932,3481802),(14030,3481808),(14131,3481813),(14220,3481819),(14322,3481824),(14418,3481830),(14520,3481836),(14627,3481842),(14731,3481848),(14842,3481854),(14952,3481860),(15058,3481866),(15166,3481873),(15270,3481879),(15365,3481884),(15463,3481890),(15561,3481895),(15647,3481900),(15733,3481905),(15823,3481910),(15915,3481915),(16000,3481920),(16087,3481925),(16164,3481930),(16238,3481934),(16306,3481938),(16379,3481942),(16454,3481946),(16530,3481951),(16603,3481955),(16677,3481959),(16753,3481963),(16829,3481968),(16902,3481972),(16977,3481976),(17049,3481980),(17115,3481984),(17176,3481987),(17233,3481991),(17289,3481994),(17352,3481998),(17412,3482001),(17464,3482004),(17518,3482007),(17579,3482010),(17643,3482014),(17708,3482018),(17775,3482022),(17844,3482026),(17911,3482029),(17977,3482033),(18045,3482037),(18121,3482041),(18197,3482046),(18279,3482050),(18360,3482055),(18444,3482060),(18527,3482065),(18616,3482070),(18702,3482075),(18788,3482080),(18878,3482085),(18975,3482090),(19070,3482096),(19157,3482101),(19233,3482105),(19308,3482109),(19390,3482114),(19471,3482119),(19559,3482124),(19650,3482129),(19750,3482134),(19850,3482140),(19944,3482146),(20034,3482151),(20125,3482156),(20216,3482161),(20303,3482166),(20389,3482171),(20469,3482175),(20544,3482180),(20618,3482184),(20699,3482189),(20771,3482193),(20848,3482197),(20921,3482201),(20999,3482206),(21072,3482210),(21147,3482214),(21221,3482218),(21290,3482222),(21357,3482226),(21421,3482230),(21479,3482233),(21537,3482236),(21598,3482240),(21655,3482243),(21704,3482246),(21750,3482249),(21802,3482252),(21855,3482255),(21912,3482258),(21973,3482261),(22033,3482265),(22090,3482268),(22151,3482271),(22215,3482275),(22281,3482279),(22340,3482282),(22401,3482286),(22462,3482289),(22532,3482293),(22610,3482298),(22695,3482302),(22779,3482307),(22864,3482312),(22951,3482317),(23042,3482322),(23139,3482328),(23230,3482333),(23317,3482338),(23404,3482343),(23488,3482348),(23578,3482353),(23669,3482358),(23758,3482363),(23838,3482368),(23924,3482373),(24008,3482377),(24086,3482382),(24166,3482386),(24242,3482391),(24321,3482395),(24396,3482399),(24472,3482404),(24544,3482408),(24617,3482412),(24690,3482416),(24759,3482420),(24827,3482424),(24896,3482428),(24963,3482432),(25035,3482436),(25105,3482440),(25176,3482444),(25245,3482448),(25318,3482452),(25393,3482456),(25471,3482461),(25552,3482465),(25636,3482470),(25713,3482474),(25791,3482479),(25878,3482484),(25964,3482489),(26047,3482494)]
set_option maxRecDepth 100000 in
def cp69 : List (ℕ × ℕ) := [(26136,3482499),(26228,3482504),(26320,3482509),(26403,3482514),(26485,3482518),(26567,3482523),(26653,3482528),(26743,3482533),(26837,3482539),(26938,3482544),(27046,3482550),(27152,3482556),(27277,3482564),(27404,3482571),(27540,3482579),(27688,3482587),(27840,3482596),(27987,3482604),(28130,3482612),(28275,3482620),(28425,3482629),(28573,3482637),(28720,3482646),(28860,3482654),(28992,3482661),(29120,3482669),(29259,3482676),(29387,3482684),(29517,3482691),(29646,3482698),(29769,3482705),(29896,3482713),(30023,3482720),(30139,3482726),(30256,3482733),(30369,3482740),(30481,3482746),(30590,3482752),(30704,3482759),(30824,3482765),(30951,3482773),(31076,3482780),(31201,3482787),(31334,3482794),(31456,3482801),(31569,3482808),(31682,3482814),(31785,3482820),(31888,3482826),(31988,3482832),(32088,3482837),(32186,3482843),(32286,3482849),(32386,3482854),(32484,3482860),(32578,3482865),(32675,3482871),(32775,3482876),(32883,3482883),(32994,3482889),(33100,3482895),(33203,3482901),(33292,3482906),(33378,3482911),(33463,3482916),(33549,3482920),(33643,3482926),(33736,3482931),(33832,3482937),(33929,3482942),(34031,3482948),(34122,3482953),(34214,3482958),(34308,3482964),(34396,3482969),(34484,3482974),(34568,3482978),(34657,3482983),(34744,3482988),(34831,3482993),(34923,3482999),(35021,3483004),(35116,3483009),(35202,3483014),(35286,3483019),(35369,3483024),(35456,3483029),(35544,3483034),(35636,3483039),(35729,3483044),(35824,3483050),(35923,3483055),(36019,3483061),(36114,3483066),(36214,3483072),(36320,3483078),(36425,3483084),(36534,3483090),(36646,3483096),(36751,3483102),(36856,3483108),(36955,3483114),(37052,3483119),(37162,3483126),(37270,3483132),(37370,3483137),(37480,3483144),(37588,3483150),(37692,3483156),(37789,3483161),(37892,3483167),(37996,3483173),(38102,3483179),(38215,3483185),(38322,3483192),(38427,3483197),(38537,3483204),(38646,3483210),(38764,3483217),(38877,3483223),(38987,3483229),(39106,3483236),(39229,3483243),(39350,3483250),(39480,3483257),(39601,3483264),(39720,3483271),(39843,3483278),(39962,3483285),(40084,3483292),(40206,3483298)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main : ∀ x : ℝ, 90000000 ≤ x → x < 100000000 →
    |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3 := by
  have a1 : ∀ q ∈ L30, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 30 := by decide +kernel
  have a2 := compl_of_eq (L := L30) (B := 30) (by decide +kernel)
  have b1 : ∀ q ∈ L876, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 870 := by decide +kernel
  have b2 := compl_of_eq (L := L876) (B := 876) (by decide +kernel)
  have c1 : ∀ q ∈ LB, 30 * q.2 % q.1 = 1 ∧ 2 ≤ q.1 ∧ q.1 < 492390 := by decide +kernel
  have c2 := compl_of_eq (L := LB) (B := 10038) (by decide +kernel)
  have i0 : Inv 30 (4271774, 4271775, 0) := inv_30 (by decide +kernel)
  have l0 : lc (30 + 30 * 0) 643155 = true := by decide +kernel
  have r0 : runC 30 28 5 L30 0 643155 cp0 (4271774, 4271775, 0) = (true, 28, (157438736, 155627606, 32)) := by
    decide +kernel
  have h0 := runC_spec (N := 30) (S := 28) (B := 30) (d := 5) (L := L30) (by norm_num) (by norm_num) (dataOK_of a1 (by norm_num) a2 (by norm_num))
    (by norm_num) cp0 0 643155 (4271774, 4271775, 0) (by norm_num) l0 (Inv_cast (by norm_num) i0) (by rw [r0])
  rw [r0] at h0
  have i1 := h0
  have l1 : lc (870 + 30 * 0) 1279901 = true := by decide +kernel
  have r1 : runC 870 16384 14 L876 0 1279901 cp1 (157438736, 155627606, 32) = (true, 137, (923852145, 920841786, 106)) := by
    decide +kernel
  have h1 := runC_spec (N := 870) (S := 16384) (B := 876) (d := 14) (L := L876) (by norm_num) (by norm_num) (dataOK_of b1 (by norm_num) b2 (by norm_num))
    (by norm_num) cp1 0 1279901 (157438736, 155627606, 32) (by norm_num) l1 (Inv_cast (by norm_num) i1) (by rw [r1])
  rw [r1] at h1
  have i2 := h1
  have l2 : lc (870 + 30 * 137) 1609817 = true := by decide +kernel
  have r2 : runC 870 16384 14 L876 137 1609817 cp2 (923852145, 920841786, 106) = (true, 1329, (7644517533, 7631754554, 199)) := by
    decide +kernel
  have h2 := runC_spec (N := 870) (S := 16384) (B := 876) (d := 14) (L := L876) (by norm_num) (by norm_num) (dataOK_of b1 (by norm_num) b2 (by norm_num))
    (by norm_num) cp2 137 1609817 (923852145, 920841786, 106) (by norm_num) l2 (Inv_cast (by norm_num) i2) (by rw [r2])
  rw [r2] at h2
  have i3 := h2
  have l3 : lc (870 + 30 * 1329) 2007257 = true := by decide +kernel
  have r3 : runC 870 16384 14 L876 1329 2007257 cp3 (7644517533, 7631754554, 199) = (true, 11935, (67795337106, 67708990286, 630)) := by
    decide +kernel
  have h3 := runC_spec (N := 870) (S := 16384) (B := 876) (d := 14) (L := L876) (by norm_num) (by norm_num) (dataOK_of b1 (by norm_num) b2 (by norm_num))
    (by norm_num) cp3 1329 2007257 (7644517533, 7631754554, 199) (by norm_num) l3 (Inv_cast (by norm_num) i3) (by rw [r3])
  rw [r3] at h3
  have i4 := h3
  have l4 : lc (870 + 30 * 11935) 2418711 = true := by decide +kernel
  have r4 : runC 870 16384 14 L876 11935 2418711 cp4 (67795337106, 67708990286, 630) = (true, 16384, (92943287865, 92828997574, 787)) := by
    decide +kernel
  have h4 := runC_spec (N := 870) (S := 16384) (B := 876) (d := 14) (L := L876) (by norm_num) (by norm_num) (dataOK_of b1 (by norm_num) b2 (by norm_num))
    (by norm_num) cp4 11935 2418711 (67795337106, 67708990286, 630) (by norm_num) l4 (Inv_cast (by norm_num) i4) (by rw [r4])
  rw [r4] at h4
  have i5 := h4
  have l5 : lc (492390 + 30 * 0) 2478498 = true := by decide +kernel
  have r5 : runC 492390 65536 16 LB 0 2478498 cp5 (92943287865, 92828997574, 787) = (true, 12354, (163026366756, 162834950083, 1210)) := by
    decide +kernel
  have h5 := runC_spec (N := 492390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp5 0 2478498 (92943287865, 92828997574, 787) (by norm_num) l5 (Inv_cast (by norm_num) i5) (by rw [r5])
  rw [r5] at h5
  have i6 := h5
  have l6 : lc (492390 + 30 * 12354) 2584611 = true := by decide +kernel
  have r6 : runC 492390 65536 16 LB 12354 2584611 cp6 (163026366756, 162834950083, 1210) = (true, 34019, (285944463713, 285623202082, 1915)) := by
    decide +kernel
  have h6 := runC_spec (N := 492390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp6 12354 2584611 (163026366756, 162834950083, 1210) (by norm_num) l6 (Inv_cast (by norm_num) i6) (by rw [r6])
  rw [r6] at h6
  have i7 := h6
  have l7 : lc (492390 + 30 * 34019) 2690769 = true := by decide +kernel
  have r7 : runC 492390 65536 16 LB 34019 2690769 cp7 (285944463713, 285623202082, 1915) = (true, 65536, (464504307507, 464007298450, 2865)) := by
    decide +kernel
  have h7 := runC_spec (N := 492390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp7 34019 2690769 (285944463713, 285623202082, 1915) (by norm_num) l7 (Inv_cast (by norm_num) i7) (by rw [r7])
  rw [r7] at h7
  have i8 := h7
  have l8 : lc (2458470 + 30 * 0) 2782570 = true := by decide +kernel
  have r8 : runC 2458470 65536 16 LB 0 2782570 cp8 (464504307507, 464007298450, 2865) = (true, 49943, (747854919403, 747122027590, 4138)) := by
    decide +kernel
  have h8 := runC_spec (N := 2458470) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp8 0 2782570 (464504307507, 464007298450, 2865) (by norm_num) l8 (Inv_cast (by norm_num) i8) (by rw [r8])
  rw [r8] at h8
  have i9 := h8
  have l9 : lc (2458470 + 30 * 49943) 2872559 = true := by decide +kernel
  have r9 : runC 2458470 65536 16 LB 49943 2872559 cp9 (747854919403, 747122027590, 4138) = (true, 65536, (836112796985, 835315049141, 4488)) := by
    decide +kernel
  have h9 := runC_spec (N := 2458470) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp9 49943 2872559 (747854919403, 747122027590, 4138) (by norm_num) l9 (Inv_cast (by norm_num) i9) (by rw [r9])
  rw [r9] at h9
  have i10 := h9
  have l10 : lc (4424550 + 30 * 0) 2893689 = true := by decide +kernel
  have r10 : runC 4424550 65536 16 LB 0 2893689 cp10 (836112796985, 835315049141, 4488) = (true, 65536, (1207799929155, 1206751305877, 5839)) := by
    decide +kernel
  have h10 := runC_spec (N := 4424550) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp10 0 2893689 (836112796985, 835315049141, 4488) (by norm_num) l10 (Inv_cast (by norm_num) i10) (by rw [r10])
  rw [r10] at h10
  have i11 := h10
  have l11 : lc (6390630 + 30 * 0) 2963213 = true := by decide +kernel
  have r11 : runC 6390630 65536 16 LB 0 2963213 cp11 (1207799929155, 1206751305877, 5839) = (true, 65536, (1579648950674, 1578375098733, 7049)) := by
    decide +kernel
  have h11 := runC_spec (N := 6390630) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp11 0 2963213 (1207799929155, 1206751305877, 5839) (by norm_num) l11 (Inv_cast (by norm_num) i11) (by rw [r11])
  rw [r11] at h11
  have i12 := h11
  have l12 : lc (8356710 + 30 * 0) 3013935 = true := by decide +kernel
  have r12 : runC 8356710 65536 16 LB 0 3013935 cp12 (1579648950674, 1578375098733, 7049) = (true, 65536, (1951066242349, 1949588338234, 8143)) := by
    decide +kernel
  have h12 := runC_spec (N := 8356710) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp12 0 3013935 (1579648950674, 1578375098733, 7049) (by norm_num) l12 (Inv_cast (by norm_num) i12) (by rw [r12])
  rw [r12] at h12
  have i13 := h12
  have l13 : lc (10322790 + 30 * 0) 3053889 = true := by decide +kernel
  have r13 : runC 10322790 65536 16 LB 0 3053889 cp13 (1951066242349, 1949588338234, 8143) = (true, 65536, (2323137541657, 2321471113304, 9154)) := by
    decide +kernel
  have h13 := runC_spec (N := 10322790) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp13 0 3053889 (1951066242349, 1949588338234, 8143) (by norm_num) l13 (Inv_cast (by norm_num) i13) (by rw [r13])
  rw [r13] at h13
  have i14 := h13
  have l14 : lc (12288870 + 30 * 0) 3086856 = true := by decide +kernel
  have r14 : runC 12288870 65536 16 LB 0 3086856 cp14 (2323137541657, 2321471113304, 9154) = (true, 65536, (2694646237183, 2692802597474, 10105)) := by
    decide +kernel
  have h14 := runC_spec (N := 12288870) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp14 0 3086856 (2323137541657, 2321471113304, 9154) (by norm_num) l14 (Inv_cast (by norm_num) i14) (by rw [r14])
  rw [r14] at h14
  have i15 := h14
  have l15 : lc (14254950 + 30 * 0) 3114920 = true := by decide +kernel
  have r15 : runC 14254950 65536 16 LB 0 3114920 cp15 (2694646237183, 2692802597474, 10105) = (true, 65536, (3066400483712, 3064389683446, 11000)) := by
    decide +kernel
  have h15 := runC_spec (N := 14254950) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp15 0 3114920 (2694646237183, 2692802597474, 10105) (by norm_num) l15 (Inv_cast (by norm_num) i15) (by rw [r15])
  rw [r15] at h15
  have i16 := h15
  have l16 : lc (16221030 + 30 * 0) 3139352 = true := by decide +kernel
  have r16 : runC 16221030 65536 16 LB 0 3139352 cp16 (3066400483712, 3064389683446, 11000) = (true, 65536, (3438224116950, 3436052778101, 11861)) := by
    decide +kernel
  have h16 := runC_spec (N := 16221030) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp16 0 3139352 (3066400483712, 3064389683446, 11000) (by norm_num) l16 (Inv_cast (by norm_num) i16) (by rw [r16])
  rw [r16] at h16
  have i17 := h16
  have l17 : lc (18187110 + 30 * 0) 3160986 = true := by decide +kernel
  have r17 : runC 18187110 65536 16 LB 0 3160986 cp17 (3438224116950, 3436052778101, 11861) = (true, 65536, (3810103681401, 3807777528023, 12690)) := by
    decide +kernel
  have h17 := runC_spec (N := 18187110) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp17 0 3160986 (3438224116950, 3436052778101, 11861) (by norm_num) l17 (Inv_cast (by norm_num) i17) (by rw [r17])
  rw [r17] at h17
  have i18 := h17
  have l18 : lc (20153190 + 30 * 0) 3180397 = true := by decide +kernel
  have r18 : runC 20153190 65536 16 LB 0 3180397 cp18 (3810103681401, 3807777528023, 12690) = (true, 65536, (4181854955009, 4179380952416, 13482)) := by
    decide +kernel
  have h18 := runC_spec (N := 20153190) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp18 0 3180397 (3810103681401, 3807777528023, 12690) (by norm_num) l18 (Inv_cast (by norm_num) i18) (by rw [r18])
  rw [r18] at h18
  have i19 := h18
  have l19 : lc (22119270 + 30 * 0) 3197999 = true := by decide +kernel
  have r19 : runC 22119270 65536 16 LB 0 3197999 cp19 (4181854955009, 4179380952416, 13482) = (true, 65536, (4553407223923, 4550790818610, 14245)) := by
    decide +kernel
  have h19 := runC_spec (N := 22119270) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp19 0 3197999 (4181854955009, 4179380952416, 13482) (by norm_num) l19 (Inv_cast (by norm_num) i19) (by rw [r19])
  rw [r19] at h19
  have i20 := h19
  have l20 : lc (24085350 + 30 * 0) 3214102 = true := by decide +kernel
  have r20 : runC 24085350 65536 16 LB 0 3214102 cp20 (4553407223923, 4550790818610, 14245) = (true, 65536, (4925071261361, 4922312201590, 15008)) := by
    decide +kernel
  have h20 := runC_spec (N := 24085350) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp20 0 3214102 (4553407223923, 4550790818610, 14245) (by norm_num) l20 (Inv_cast (by norm_num) i20) (by rw [r20])
  rw [r20] at h20
  have i21 := h20
  have l21 : lc (26051430 + 30 * 0) 3228940 = true := by decide +kernel
  have r21 : runC 26051430 65536 16 LB 0 3228940 cp21 (4925071261361, 4922312201590, 15008) = (true, 65536, (5297018060976, 5294125289313, 15722)) := by
    decide +kernel
  have h21 := runC_spec (N := 26051430) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp21 0 3228940 (4925071261361, 4922312201590, 15008) (by norm_num) l21 (Inv_cast (by norm_num) i21) (by rw [r21])
  rw [r21] at h21
  have i22 := h21
  have l22 : lc (28017510 + 30 * 0) 3242698 = true := by decide +kernel
  have r22 : runC 28017510 65536 16 LB 0 3242698 cp22 (5297018060976, 5294125289313, 15722) = (true, 65536, (5668782734504, 5665760652583, 16414)) := by
    decide +kernel
  have h22 := runC_spec (N := 28017510) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp22 0 3242698 (5297018060976, 5294125289313, 15722) (by norm_num) l22 (Inv_cast (by norm_num) i22) (by rw [r22])
  rw [r22] at h22
  have i23 := h22
  have l23 : lc (29983590 + 30 * 0) 3255523 = true := by decide +kernel
  have r23 : runC 29983590 65536 16 LB 0 3255523 cp23 (5668782734504, 5665760652583, 16414) = (true, 65536, (6040612527339, 6037461662527, 17103)) := by
    decide +kernel
  have h23 := runC_spec (N := 29983590) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp23 0 3255523 (5668782734504, 5665760652583, 16414) (by norm_num) l23 (Inv_cast (by norm_num) i23) (by rw [r23])
  rw [r23] at h23
  have i24 := h23
  have l24 : lc (31949670 + 30 * 0) 3267532 = true := by decide +kernel
  have r24 : runC 31949670 65536 16 LB 0 3267532 cp24 (6040612527339, 6037461662527, 17103) = (true, 65536, (6412723272904, 6409444119353, 17789)) := by
    decide +kernel
  have h24 := runC_spec (N := 31949670) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp24 0 3267532 (6040612527339, 6037461662527, 17103) (by norm_num) l24 (Inv_cast (by norm_num) i24) (by rw [r24])
  rw [r24] at h24
  have i25 := h24
  have l25 : lc (33915750 + 30 * 0) 3278825 = true := by decide +kernel
  have r25 : runC 33915750 65536 16 LB 0 3278825 cp25 (6412723272904, 6409444119353, 17789) = (true, 65536, (6783523454793, 6780122908849, 18438)) := by
    decide +kernel
  have h25 := runC_spec (N := 33915750) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp25 0 3278825 (6412723272904, 6409444119353, 17789) (by norm_num) l25 (Inv_cast (by norm_num) i25) (by rw [r25])
  rw [r25] at h25
  have i26 := h25
  have l26 : lc (35881830 + 30 * 0) 3289481 = true := by decide +kernel
  have r26 : runC 35881830 65536 16 LB 0 3289481 cp26 (6783523454793, 6780122908849, 18438) = (true, 65536, (7155209681196, 7151691689086, 19065)) := by
    decide +kernel
  have h26 := runC_spec (N := 35881830) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp26 0 3289481 (6783523454793, 6780122908849, 18438) (by norm_num) l26 (Inv_cast (by norm_num) i26) (by rw [r26])
  rw [r26] at h26
  have i27 := h26
  have l27 : lc (37847910 + 30 * 0) 3299568 = true := by decide +kernel
  have r27 : runC 37847910 65536 16 LB 0 3299568 cp27 (7155209681196, 7151691689086, 19065) = (true, 65536, (7527968513935, 7524335237913, 19682)) := by
    decide +kernel
  have h27 := runC_spec (N := 37847910) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp27 0 3299568 (7155209681196, 7151691689086, 19065) (by norm_num) l27 (Inv_cast (by norm_num) i27) (by rw [r27])
  rw [r27] at h27
  have i28 := h27
  have l28 : lc (39813990 + 30 * 0) 3309144 = true := by decide +kernel
  have r28 : runC 39813990 65536 16 LB 0 3309144 cp28 (7527968513935, 7524335237913, 19682) = (true, 65536, (7899239279541, 7895492496977, 20289)) := by
    decide +kernel
  have h28 := runC_spec (N := 39813990) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp28 0 3309144 (7527968513935, 7524335237913, 19682) (by norm_num) l28 (Inv_cast (by norm_num) i28) (by rw [r28])
  rw [r28] at h28
  have i29 := h28
  have l29 : lc (41780070 + 30 * 0) 3318259 = true := by decide +kernel
  have r29 : runC 41780070 65536 16 LB 0 3318259 cp29 (7899239279541, 7895492496977, 20289) = (true, 65536, (8270669962640, 8266809289051, 20897)) := by
    decide +kernel
  have h29 := runC_spec (N := 41780070) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp29 0 3318259 (7899239279541, 7895492496977, 20289) (by norm_num) l29 (Inv_cast (by norm_num) i29) (by rw [r29])
  rw [r29] at h29
  have i30 := h29
  have l30 : lc (43746150 + 30 * 0) 3326955 = true := by decide +kernel
  have r30 : runC 43746150 65536 16 LB 0 3326955 cp30 (8270669962640, 8266809289051, 20897) = (true, 65536, (8643155006941, 8639179180873, 21514)) := by
    decide +kernel
  have h30 := runC_spec (N := 43746150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp30 0 3326955 (8270669962640, 8266809289051, 20897) (by norm_num) l30 (Inv_cast (by norm_num) i30) (by rw [r30])
  rw [r30] at h30
  have i31 := h30
  have l31 : lc (45712230 + 30 * 0) 3335268 = true := by decide +kernel
  have r31 : runC 45712230 65536 16 LB 0 3335268 cp31 (8643155006941, 8639179180873, 21514) = (true, 65536, (9014512139322, 9010425473961, 22106)) := by
    decide +kernel
  have h31 := runC_spec (N := 45712230) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp31 0 3335268 (8643155006941, 8639179180873, 21514) (by norm_num) l31 (Inv_cast (by norm_num) i31) (by rw [r31])
  rw [r31] at h31
  have i32 := h31
  have l32 : lc (47678310 + 30 * 0) 3343231 = true := by decide +kernel
  have r32 : runC 47678310 65536 16 LB 0 3343231 cp32 (9014512139322, 9010425473961, 22106) = (true, 65536, (9386345857142, 9382152209360, 22677)) := by
    decide +kernel
  have h32 := runC_spec (N := 47678310) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp32 0 3343231 (9014512139322, 9010425473961, 22106) (by norm_num) l32 (Inv_cast (by norm_num) i32) (by rw [r32])
  rw [r32] at h32
  have i33 := h32
  have l33 : lc (49644390 + 30 * 0) 3350872 = true := by decide +kernel
  have r33 : runC 49644390 65536 16 LB 0 3350872 cp33 (9386345857142, 9382152209360, 22677) = (true, 65536, (9758176040277, 9753878596409, 23232)) := by
    decide +kernel
  have h33 := runC_spec (N := 49644390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp33 0 3350872 (9386345857142, 9382152209360, 22677) (by norm_num) l33 (Inv_cast (by norm_num) i33) (by rw [r33])
  rw [r33] at h33
  have i34 := h33
  have l34 : lc (51610470 + 30 * 0) 3358216 = true := by decide +kernel
  have r34 : runC 51610470 65536 16 LB 0 3358216 cp34 (9758176040277, 9753878596409, 23232) = (true, 65536, (10129641379075, 10125242604442, 23772)) := by
    decide +kernel
  have h34 := runC_spec (N := 51610470) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp34 0 3358216 (9758176040277, 9753878596409, 23232) (by norm_num) l34 (Inv_cast (by norm_num) i34) (by rw [r34])
  rw [r34] at h34
  have i35 := h34
  have l35 : lc (53576550 + 30 * 0) 3365286 = true := by decide +kernel
  have r35 : runC 53576550 65536 16 LB 0 3365286 cp35 (10129641379075, 10125242604442, 23772) = (true, 65536, (10501011489810, 10496513013229, 24303)) := by
    decide +kernel
  have h35 := runC_spec (N := 53576550) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp35 0 3365286 (10129641379075, 10125242604442, 23772) (by norm_num) l35 (Inv_cast (by norm_num) i35) (by rw [r35])
  rw [r35] at h35
  have i36 := h35
  have l36 : lc (55542630 + 30 * 0) 3372101 = true := by decide +kernel
  have r36 : runC 55542630 65536 16 LB 0 3372101 cp36 (10501011489810, 10496513013229, 24303) = (true, 65536, (10873413233117, 10868816317969, 24828)) := by
    decide +kernel
  have h36 := runC_spec (N := 55542630) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp36 0 3372101 (10501011489810, 10496513013229, 24303) (by norm_num) l36 (Inv_cast (by norm_num) i36) (by rw [r36])
  rw [r36] at h36
  have i37 := h36
  have l37 : lc (57508710 + 30 * 0) 3378679 = true := by decide +kernel
  have r37 : runC 57508710 65536 16 LB 0 3378679 cp37 (10873413233117, 10868816317969, 24828) = (true, 65536, (11244675158171, 11239980959962, 25347)) := by
    decide +kernel
  have h37 := runC_spec (N := 57508710) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp37 0 3378679 (10873413233117, 10868816317969, 24828) (by norm_num) l37 (Inv_cast (by norm_num) i37) (by rw [r37])
  rw [r37] at h37
  have i38 := h37
  have l38 : lc (59474790 + 30 * 0) 3385035 = true := by decide +kernel
  have r38 : runC 59474790 65536 16 LB 0 3385035 cp38 (11244675158171, 11239980959962, 25347) = (true, 65536, (11616375752399, 11611584453841, 25865)) := by
    decide +kernel
  have h38 := runC_spec (N := 59474790) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp38 0 3385035 (11244675158171, 11239980959962, 25347) (by norm_num) l38 (Inv_cast (by norm_num) i38) (by rw [r38])
  rw [r38] at h38
  have i39 := h38
  have l39 : lc (61440870 + 30 * 0) 3391185 = true := by decide +kernel
  have r39 : runC 61440870 65536 16 LB 0 3391185 cp39 (11616375752399, 11611584453841, 25865) = (true, 65536, (11988082252251, 11983193984710, 26383)) := by
    decide +kernel
  have h39 := runC_spec (N := 61440870) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp39 0 3391185 (11616375752399, 11611584453841, 25865) (by norm_num) l39 (Inv_cast (by norm_num) i39) (by rw [r39])
  rw [r39] at h39
  have i40 := h39
  have l40 : lc (63406950 + 30 * 0) 3397142 = true := by decide +kernel
  have r40 : runC 63406950 65536 16 LB 0 3397142 cp40 (11988082252251, 11983193984710, 26383) = (true, 65536, (12359536240265, 12354550768642, 26901)) := by
    decide +kernel
  have h40 := runC_spec (N := 63406950) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp40 0 3397142 (11988082252251, 11983193984710, 26383) (by norm_num) l40 (Inv_cast (by norm_num) i40) (by rw [r40])
  rw [r40] at h40
  have i41 := h40
  have l41 : lc (65373030 + 30 * 0) 3402916 = true := by decide +kernel
  have r41 : runC 65373030 65536 16 LB 0 3402916 cp41 (12359536240265, 12354550768642, 26901) = (true, 65536, (12732153549622, 12727069950702, 27425)) := by
    decide +kernel
  have h41 := runC_spec (N := 65373030) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp41 0 3402916 (12359536240265, 12354550768642, 26901) (by norm_num) l41 (Inv_cast (by norm_num) i41) (by rw [r41])
  rw [r41] at h41
  have i42 := h41
  have l42 : lc (67339110 + 30 * 0) 3408519 = true := by decide +kernel
  have r42 : runC 67339110 65536 16 LB 0 3408519 cp42 (12732153549622, 12727069950702, 27425) = (true, 65536, (13103570204979, 13098388029691, 27951)) := by
    decide +kernel
  have h42 := runC_spec (N := 67339110) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp42 0 3408519 (12732153549622, 12727069950702, 27425) (by norm_num) l42 (Inv_cast (by norm_num) i42) (by rw [r42])
  rw [r42] at h42
  have i43 := h42
  have l43 : lc (69305190 + 30 * 0) 3413961 = true := by decide +kernel
  have r43 : runC 69305190 65536 16 LB 0 3413961 cp43 (13103570204979, 13098388029691, 27951) = (true, 65536, (13475594988649, 13470316901050, 28462)) := by
    decide +kernel
  have h43 := runC_spec (N := 69305190) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp43 0 3413961 (13103570204979, 13098388029691, 27951) (by norm_num) l43 (Inv_cast (by norm_num) i43) (by rw [r43])
  rw [r43] at h43
  have i44 := h43
  have l44 : lc (71271270 + 30 * 0) 3419251 = true := by decide +kernel
  have r44 : runC 71271270 65536 16 LB 0 3419251 cp44 (13475594988649, 13470316901050, 28462) = (true, 65536, (13847667899066, 13842296512842, 28960)) := by
    decide +kernel
  have h44 := runC_spec (N := 71271270) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp44 0 3419251 (13475594988649, 13470316901050, 28462) (by norm_num) l44 (Inv_cast (by norm_num) i44) (by rw [r44])
  rw [r44] at h44
  have i45 := h44
  have l45 : lc (73237350 + 30 * 0) 3424397 = true := by decide +kernel
  have r45 : runC 73237350 65536 16 LB 0 3424397 cp45 (13847667899066, 13842296512842, 28960) = (true, 65536, (14219182713459, 14213720188816, 29446)) := by
    decide +kernel
  have h45 := runC_spec (N := 73237350) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp45 0 3424397 (13847667899066, 13842296512842, 28960) (by norm_num) l45 (Inv_cast (by norm_num) i45) (by rw [r45])
  rw [r45] at h45
  have i46 := h45
  have l46 : lc (75203430 + 30 * 0) 3429406 = true := by decide +kernel
  have r46 : runC 75203430 65536 16 LB 0 3429406 cp46 (14219182713459, 14213720188816, 29446) = (true, 65536, (14591109771671, 14585558205500, 29922)) := by
    decide +kernel
  have h46 := runC_spec (N := 75203430) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp46 0 3429406 (14219182713459, 14213720188816, 29446) (by norm_num) l46 (Inv_cast (by norm_num) i46) (by rw [r46])
  rw [r46] at h46
  have i47 := h46
  have l47 : lc (77169510 + 30 * 0) 3434286 = true := by decide +kernel
  have r47 : runC 77169510 65536 16 LB 0 3434286 cp47 (14591109771671, 14585558205500, 29922) = (true, 65536, (14962377100102, 14956738436582, 30387)) := by
    decide +kernel
  have h47 := runC_spec (N := 77169510) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp47 0 3434286 (14591109771671, 14585558205500, 29922) (by norm_num) l47 (Inv_cast (by norm_num) i47) (by rw [r47])
  rw [r47] at h47
  have i48 := h47
  have l48 : lc (79135590 + 30 * 0) 3439043 = true := by decide +kernel
  have r48 : runC 79135590 65536 16 LB 0 3439043 cp48 (14962377100102, 14956738436582, 30387) = (true, 65536, (15334568751982, 15328844257186, 30845)) := by
    decide +kernel
  have h48 := runC_spec (N := 79135590) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp48 0 3439043 (14962377100102, 14956738436582, 30387) (by norm_num) l48 (Inv_cast (by norm_num) i48) (by rw [r48])
  rw [r48] at h48
  have i49 := h48
  have l49 : lc (81101670 + 30 * 0) 3443684 = true := by decide +kernel
  have r49 : runC 81101670 65536 16 LB 0 3443684 cp49 (15334568751982, 15328844257186, 30845) = (true, 65536, (15706480555030, 15700671840125, 31294)) := by
    decide +kernel
  have h49 := runC_spec (N := 81101670) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp49 0 3443684 (15334568751982, 15328844257186, 30845) (by norm_num) l49 (Inv_cast (by norm_num) i49) (by rw [r49])
  rw [r49] at h49
  have i50 := h49
  have l50 : lc (83067750 + 30 * 0) 3448214 = true := by decide +kernel
  have r50 : runC 83067750 65536 16 LB 0 3448214 cp50 (15706480555030, 15700671840125, 31294) = (true, 65536, (16077405423181, 16071513841799, 31736)) := by
    decide +kernel
  have h50 := runC_spec (N := 83067750) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp50 0 3448214 (15706480555030, 15700671840125, 31294) (by norm_num) l50 (Inv_cast (by norm_num) i50) (by rw [r50])
  rw [r50] at h50
  have i51 := h50
  have l51 : lc (85033830 + 30 * 0) 3452637 = true := by decide +kernel
  have r51 : runC 85033830 65536 16 LB 0 3452637 cp51 (16077405423181, 16071513841799, 31736) = (true, 65536, (16449321960200, 16443348382828, 32174)) := by
    decide +kernel
  have h51 := runC_spec (N := 85033830) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp51 0 3452637 (16077405423181, 16071513841799, 31736) (by norm_num) l51 (Inv_cast (by norm_num) i51) (by rw [r51])
  rw [r51] at h51
  have i52 := h51
  have l52 : lc (86999910 + 30 * 0) 3456959 = true := by decide +kernel
  have r52 : runC 86999910 65536 16 LB 0 3456959 cp52 (16449321960200, 16443348382828, 32174) = (true, 65536, (16821266395311, 16815211976021, 32606)) := by
    decide +kernel
  have h52 := runC_spec (N := 86999910) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp52 0 3456959 (16449321960200, 16443348382828, 32174) (by norm_num) l52 (Inv_cast (by norm_num) i52) (by rw [r52])
  rw [r52] at h52
  have i53 := h52
  have l53 : lc (88965990 + 30 * 0) 3461185 = true := by decide +kernel
  have r53 : runC 88965990 65536 16 LB 0 3461185 cp53 (16821266395311, 16815211976021, 32606) = (true, 34467, (17016033334667, 17009939872732, 32815)) := by
    decide +kernel
  have h53 := runC_spec (N := 88965990) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp53 0 3461185 (16821266395311, 16815211976021, 32606) (by norm_num) l53 (Inv_cast (by norm_num) i53) (by rw [r53])
  rw [r53] at h53
  have i54 := h53
  have l54 : lc (88965990 + 30 * 34467) 3463370 = true := by decide +kernel
  have r54 : runR 88965990 65536 16 LB 34467 3463370 cp54 (17016033334667, 17009939872732, 32815) = (true, 46306, (17083714837448, 17077621465744, 32815)) := by
    decide +kernel
  have h54 := runR_spec (N := 88965990) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp54 34467 3463370 (17016033334667, 17009939872732, 32815) (by norm_num) l54 (Inv_cast (by norm_num) i54) (by rw [r54])
  rw [r54] at h54
  have i55 := h54.1
  have w54 : CovR 90000000 90355170 := CovR_cast h54.2 (by norm_num) (by norm_num)
  have l55 : lc (88965990 + 30 * 46306) 3464115 = true := by decide +kernel
  have r55 : runR 88965990 65536 16 LB 46306 3464115 cp55 (17083714837448, 17077621465744, 32815) = (true, 65536, (17192822194391, 17186729036050, 32815)) := by
    decide +kernel
  have h55 := runR_spec (N := 88965990) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp55 46306 3464115 (17083714837448, 17077621465744, 32815) (by norm_num) l55 (Inv_cast (by norm_num) i55) (by rw [r55])
  rw [r55] at h55
  have i56 := h55.1
  have w55 : CovR 90000000 90932070 := (w54).trans (CovR_cast h55.2 (by norm_num) (by norm_num))
  have l56 : lc (90932070 + 30 * 0) 3465319 = true := by decide +kernel
  have r56 : runR 90932070 65536 16 LB 0 3465319 cp56 (17192822194391, 17186729036050, 32815) = (true, 30169, (17363888666850, 17357795918926, 32815)) := by
    decide +kernel
  have h56 := runR_spec (N := 90932070) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp56 0 3465319 (17192822194391, 17186729036050, 32815) (by norm_num) l56 (Inv_cast (by norm_num) i56) (by rw [r56])
  rw [r56] at h56
  have i57 := h56.1
  have w56 : CovR 90000000 91837140 := (w55).trans (CovR_cast h56.2 (by norm_num) (by norm_num))
  have l57 : lc (90932070 + 30 * 30169) 3467191 = true := by decide +kernel
  have r57 : runR 90932070 65536 16 LB 30169 3467191 cp57 (17363888666850, 17357795918926, 32815) = (true, 55319, (17506338679395, 17500246218784, 32815)) := by
    decide +kernel
  have h57 := runR_spec (N := 90932070) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp57 30169 3467191 (17363888666850, 17357795918926, 32815) (by norm_num) l57 (Inv_cast (by norm_num) i57) (by rw [r57])
  rw [r57] at h57
  have i58 := h57.1
  have w57 : CovR 90000000 92591640 := (w56).trans (CovR_cast h57.2 (by norm_num) (by norm_num))
  have l58 : lc (90932070 + 30 * 55319) 3468739 = true := by decide +kernel
  have r58 : runR 90932070 65536 16 LB 55319 3468739 cp58 (17506338679395, 17500246218784, 32815) = (true, 65536, (17564646432625, 17558554094733, 32815)) := by
    decide +kernel
  have h58 := runR_spec (N := 90932070) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp58 55319 3468739 (17506338679395, 17500246218784, 32815) (by norm_num) l58 (Inv_cast (by norm_num) i58) (by rw [r58])
  rw [r58] at h58
  have i59 := h58.1
  have w58 : CovR 90000000 92898150 := (w57).trans (CovR_cast h58.2 (by norm_num) (by norm_num))
  have l59 : lc (92898150 + 30 * 0) 3469363 = true := by decide +kernel
  have r59 : runR 92898150 65536 16 LB 0 3469363 cp59 (17564646432625, 17558554094733, 32815) = (true, 16165, (17656066735700, 17649974534913, 32815)) := by
    decide +kernel
  have h59 := runR_spec (N := 92898150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp59 0 3469363 (17564646432625, 17558554094733, 32815) (by norm_num) l59 (Inv_cast (by norm_num) i59) (by rw [r59])
  rw [r59] at h59
  have i60 := h59.1
  have w59 : CovR 90000000 93383100 := (w58).trans (CovR_cast h59.2 (by norm_num) (by norm_num))
  have l60 : lc (92898150 + 30 * 16165) 3470348 = true := by decide +kernel
  have r60 : runR 92898150 65536 16 LB 16165 3470348 cp60 (17656066735700, 17649974534913, 32815) = (true, 29783, (17732957926733, 17726865826899, 32815)) := by
    decide +kernel
  have h60 := runR_spec (N := 92898150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp60 16165 3470348 (17656066735700, 17649974534913, 32815) (by norm_num) l60 (Inv_cast (by norm_num) i60) (by rw [r60])
  rw [r60] at h60
  have i61 := h60.1
  have w60 : CovR 90000000 93791640 := (w59).trans (CovR_cast h60.2 (by norm_num) (by norm_num))
  have l61 : lc (92898150 + 30 * 29783) 3471174 = true := by decide +kernel
  have r61 : runR 92898150 65536 16 LB 29783 3471174 cp61 (17732957926733, 17726865826899, 32815) = (true, 41661, (17800621513779, 17794529501338, 32815)) := by
    decide +kernel
  have h61 := runR_spec (N := 92898150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp61 29783 3471174 (17732957926733, 17726865826899, 32815) (by norm_num) l61 (Inv_cast (by norm_num) i61) (by rw [r61])
  rw [r61] at h61
  have i62 := h61.1
  have w61 : CovR 90000000 94147980 := (w60).trans (CovR_cast h61.2 (by norm_num) (by norm_num))
  have l62 : lc (92898150 + 30 * 41661) 3471891 = true := by decide +kernel
  have r62 : runR 92898150 65536 16 LB 41661 3471891 cp62 (17800621513779, 17794529501338, 32815) = (true, 59447, (17901467629429, 17895375765971, 32815)) := by
    decide +kernel
  have h62 := runR_spec (N := 92898150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp62 41661 3471891 (17800621513779, 17794529501338, 32815) (by norm_num) l62 (Inv_cast (by norm_num) i62) (by rw [r62])
  rw [r62] at h62
  have i63 := h62.1
  have w62 : CovR 90000000 94681560 := (w61).trans (CovR_cast h62.2 (by norm_num) (by norm_num))
  have l63 : lc (92898150 + 30 * 59447) 3472959 = true := by decide +kernel
  have r63 : runR 92898150 65536 16 LB 59447 3472959 cp63 (17901467629429, 17895375765971, 32815) = (true, 65536, (17936334485005, 17930242676723, 32815)) := by
    decide +kernel
  have h63 := runR_spec (N := 92898150) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp63 59447 3472959 (17901467629429, 17895375765971, 32815) (by norm_num) l63 (Inv_cast (by norm_num) i63) (by rw [r63])
  rw [r63] at h63
  have i64 := h63.1
  have w63 : CovR 90000000 94864230 := (w62).trans (CovR_cast h63.2 (by norm_num) (by norm_num))
  have l64 : lc (94864230 + 30 * 0) 3473324 = true := by decide +kernel
  have r64 : runR 94864230 65536 16 LB 0 3473324 cp64 (17936334485005, 17930242676723, 32815) = (true, 38852, (18156991502714, 18150900322477, 32815)) := by
    decide +kernel
  have h64 := runR_spec (N := 94864230) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp64 0 3473324 (17936334485005, 17930242676723, 32815) (by norm_num) l64 (Inv_cast (by norm_num) i64) (by rw [r64])
  rw [r64] at h64
  have i65 := h64.1
  have w64 : CovR 90000000 96029790 := (w63).trans (CovR_cast h64.2 (by norm_num) (by norm_num))
  have l65 : lc (94864230 + 30 * 38852) 3475633 = true := by decide +kernel
  have r65 : runR 94864230 65536 16 LB 38852 3475633 cp65 (18156991502714, 18150900322477, 32815) = (true, 65536, (18308385982822, 18302295201283, 32815)) := by
    decide +kernel
  have h65 := runR_spec (N := 94864230) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp65 38852 3475633 (18156991502714, 18150900322477, 32815) (by norm_num) l65 (Inv_cast (by norm_num) i65) (by rw [r65])
  rw [r65] at h65
  have i66 := h65.1
  have w65 : CovR 90000000 96830310 := (w64).trans (CovR_cast h65.2 (by norm_num) (by norm_num))
  have l66 : lc (96830310 + 30 * 0) 3477203 = true := by decide +kernel
  have r66 : runR 96830310 65536 16 LB 0 3477203 cp66 (18308385982822, 18302295201283, 32815) = (true, 42904, (18551689577831, 18545599563088, 32815)) := by
    decide +kernel
  have h66 := runR_spec (N := 96830310) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp66 0 3477203 (18308385982822, 18302295201283, 32815) (by norm_num) l66 (Inv_cast (by norm_num) i66) (by rw [r66])
  rw [r66] at h66
  have i67 := h66.1
  have w66 : CovR 90000000 98117430 := (w65).trans (CovR_cast h66.2 (by norm_num) (by norm_num))
  have l67 : lc (96830310 + 30 * 42904) 3479700 = true := by decide +kernel
  have r67 : runR 96830310 65536 16 LB 42904 3479700 cp67 (18551689577831, 18545599563088, 32815) = (true, 65536, (18679926392096, 18673836803870, 32815)) := by
    decide +kernel
  have h67 := runR_spec (N := 96830310) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp67 42904 3479700 (18551689577831, 18545599563088, 32815) (by norm_num) l67 (Inv_cast (by norm_num) i67) (by rw [r67])
  rw [r67] at h67
  have i68 := h67.1
  have w67 : CovR 90000000 98796390 := (w66).trans (CovR_cast h67.2 (by norm_num) (by norm_num))
  have l68 : lc (98796390 + 30 * 0) 3481004 = true := by decide +kernel
  have r68 : runR 98796390 65536 16 LB 0 3481004 cp68 (18679926392096, 18673836803870, 32815) = (true, 26047, (18827347044690, 18821257759516, 32815)) := by
    decide +kernel
  have h68 := runR_spec (N := 98796390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp68 0 3481004 (18679926392096, 18673836803870, 32815) (by norm_num) l68 (Inv_cast (by norm_num) i68) (by rw [r68])
  rw [r68] at h68
  have i69 := h68.1
  have w68 : CovR 90000000 99577800 := (w67).trans (CovR_cast h68.2 (by norm_num) (by norm_num))
  have l69 : lc (98796390 + 30 * 26047) 3482494 = true := by decide +kernel
  have r69 : runR 98796390 65536 16 LB 26047 3482494 cp69 (18827347044690, 18821257759516, 32815) = (true, 40206, (18907850629096, 18901761512333, 32815)) := by
    decide +kernel
  have h69 := runR_spec (N := 98796390) (S := 65536) (B := 10038) (d := 16) (L := LB) (by norm_num) (by norm_num) (dataOK_of c1 (by norm_num) c2 (by norm_num))
    (by norm_num) cp69 26047 3482494 (18827347044690, 18821257759516, 32815) (by norm_num) l69 (Inv_cast (by norm_num) i69) (by rw [r69])
  rw [r69] at h69
  have i70 := h69.1
  have w69 : CovR 90000000 100002570 := (w68).trans (CovR_cast h69.2 (by norm_num) (by norm_num))
  intro x hx1 hx2
  exact w69 x (by push_cast; linarith) (by push_cast; linarith)

end OMA.Q34

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1.H1 := by
  exact OMA.Q34.main
