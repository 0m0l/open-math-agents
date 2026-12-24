import OMAReductions.R_oeis_a352298_R1_H2_R1
import Mathlib

/-! Kernel-checked proof of `oeis-a352298.R1.H2.R1.H1`: for `60 < n ≤ 300`,
an explicit `m < 14641` has `oddPrimeWays m = n`. -/

namespace OMA.Helpers.A352298R1H2R1H1

def trial (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if q < d * d then true else if q % d = 0 then false else trial q fuel (d + 2)

def primeB (q : ℕ) : Bool := 3 ≤ q && q % 2 != 0 && trial q 60 3

theorem trial_sound (q : ℕ) : ∀ fuel d, trial q fuel d = true → ∀ e, d ≤ e → e * e ≤ q →
    e % 2 = 1 → d % 2 = 1 → ¬ e ∣ q := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ fuel ih =>
    intro d h e hde hee he hd hdiv
    simp only [trial] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with h3 | h3
      · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h e (by omega) hee he (by omega) hdiv

theorem primeB_sound (q : ℕ) (h : primeB q = true) : q.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h3, hodd⟩, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro m hm2 hms hdiv
  have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have : 2 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdiv
    omega
  · exact trial_sound q 60 3 ht m (by omega) hmm h1 rfl hdiv

theorem trial_complete (q : ℕ) : ∀ fuel d, (∀ e, d ≤ e → e * e ≤ q → ¬ e ∣ q) →
    q < (d + 2 * fuel) * (d + 2 * fuel) → trial q (fuel + 1) d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hq
    rw [trial, if_pos (by simpa using hq)]
  | succ fuel ih =>
    intro d hnd hq
    rw [trial]
    split_ifs with h1 h2
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero h2) (hnd d le_rfl (by omega))
    · exact ih (d + 2) (fun e he hee => hnd e (by omega) hee) (by
        have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by ring
        rw [this]; exact hq)

theorem primeB_complete (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (hb : q < 14641) : primeB q = true := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨h3, by omega⟩, ?_⟩
  refine trial_complete q 59 3 (fun e he hee hdiv => ?_) (by omega)
  rcases (Nat.dvd_prime hq).mp hdiv with h | h
  · omega
  · subst h; nlinarith

def isP (x : ℕ) : Bool := x == 2 || primeB x

theorem isP_iff (x : ℕ) (hx : x < 14641) : isP x = true ↔ x.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Nat.prime_two
    · exact primeB_sound x h
  · intro h
    simp only [isP, Bool.or_eq_true, beq_iff_eq]
    rcases h.eq_two_or_odd with h2 | h2
    · exact Or.inl h2
    · right
      have : 3 ≤ x := by
        have := h.two_le
        rcases Nat.eq_or_lt_of_le this with e | e
        · subst e; simp at h2
        · omega
      exact primeB_complete x h this hx

def primeMask : ℕ :=
  0x8228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def checkMask : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, x => (primeMask.testBit x == isP x) && checkMask len (x + 1)

theorem checkMask_sound : ∀ len lo, checkMask len lo = true →
    ∀ x, lo ≤ x → x < lo + len → primeMask.testBit x = isP x := by
  intro len
  induction len with
  | zero => intro lo _ x h1 h2; omega
  | succ len ih =>
    intro lo h x h1 h2
    simp only [checkMask, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem tbl0 : checkMask 3661 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem tbl1 : checkMask 3660 3661 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem tbl2 : checkMask 3660 7321 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem tbl3 : checkMask 3660 10981 = true := by decide +kernel

theorem mask_eq_isP (x : ℕ) (hx : x < 14641) : primeMask.testBit x = isP x := by
  by_cases h0 : x < 3661
  · exact checkMask_sound 3661 0 tbl0 x (by omega) h0
  by_cases h1 : x < 7321
  · exact checkMask_sound 3660 3661 tbl1 x (by omega) h1
  by_cases h2 : x < 10981
  · exact checkMask_sound 3660 7321 tbl2 x (by omega) h2
  exact checkMask_sound 3660 10981 tbl3 x (by omega) hx

theorem mask_iff (x : ℕ) (hx : x < 14641) : primeMask.testBit x = true ↔ x.Prime := by
  rw [mask_eq_isP x hx, isP_iff x hx]

def countLoop (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | len + 1, lo, acc =>
    countLoop m len (lo + 2) (if primeMask.testBit lo && primeMask.testBit (m - lo) then acc + 1 else acc)

theorem countLoop_eq (m : ℕ) : ∀ len lo acc,
    countLoop m len lo acc =
      acc + ((Finset.Ico lo (lo + 2 * len)).filter (fun p => p % 2 = lo % 2 ∧ (primeMask.testBit p && primeMask.testBit (m - p)) = true)).card := by
  intro len
  induction len with
  | zero => intro lo acc; simp [countLoop]
  | succ len ih =>
    intro lo acc
    rw [countLoop, ih]
    have hsplit : Finset.Ico lo (lo + 2 * (len + 1)) =
        insert lo (insert (lo + 1) (Finset.Ico (lo + 2) (lo + 2 + 2 * len))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnm0 : lo ∉ insert (lo + 1) (Finset.Ico (lo + 2) (lo + 2 + 2 * len)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hnm1 : lo + 1 ∉ Finset.Ico (lo + 2) (lo + 2 + 2 * len) := by
      simp only [Finset.mem_Ico]; omega
    have hmod2 : (lo + 2) % 2 = lo % 2 := by omega
    have hmod1 : ¬ ((lo + 1) % 2 = lo % 2) := by omega
    rw [hsplit, Finset.filter_insert, Finset.filter_insert]
    have hfalse1 : ¬ ((lo + 1) % 2 = lo % 2 ∧ (primeMask.testBit (lo + 1) && primeMask.testBit (m - (lo + 1))) = true) :=
      fun h => hmod1 h.1
    rw [if_neg hfalse1]
    have hcongr : (Finset.Ico (lo + 2) (lo + 2 + 2 * len)).filter
        (fun p => p % 2 = lo % 2 ∧ (primeMask.testBit p && primeMask.testBit (m - p)) = true) =
      (Finset.Ico (lo + 2) (lo + 2 + 2 * len)).filter
        (fun p => p % 2 = (lo + 2) % 2 ∧ (primeMask.testBit p && primeMask.testBit (m - p)) = true) := by
      apply Finset.filter_congr; intro p _; rw [hmod2]
    rw [hcongr]
    by_cases h : (primeMask.testBit lo && primeMask.testBit (m - lo)) = true
    · rw [if_pos h, if_pos ⟨rfl, h⟩]
      rw [Finset.card_insert_of_notMem (fun hc => by
        have := Finset.mem_of_mem_filter _ hc
        simp only [Finset.mem_Ico] at this; omega)]
      omega
    · rw [if_neg h, if_neg (fun hc => h hc.2)]

def cntFast (m : ℕ) : ℕ :=
  if m / 2 < 3 then 0 else countLoop m ((m / 2 - 1) / 2) 3 0

theorem cntFast_eq (m : ℕ) (hm : m < 14641) : OMA.S_oeis_a352298.oddPrimeWays m = cntFast m := by
  unfold OMA.S_oeis_a352298.oddPrimeWays cntFast
  split_ifs with h3
  · have : Finset.Icc 3 (m / 2) = ∅ := by ext x; simp; omega
    simp [this]
  · rw [countLoop_eq, zero_add]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp3, hpm2⟩, hp, hmp⟩
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · exact h2
      have hbound : p < 3 + 2 * ((m / 2 - 1) / 2) := by omega
      refine ⟨⟨hp3, hbound⟩, by omega, ?_⟩
      rw [Bool.and_eq_true, mask_iff p (by omega), mask_iff (m - p) (by omega)]
      exact ⟨hp, hmp⟩
    · rintro ⟨⟨hp3, hpb⟩, hodd, hmask⟩
      have hpm2 : p ≤ m / 2 := by omega
      rw [Bool.and_eq_true, mask_iff p (by omega), mask_iff (m - p) (by omega)] at hmask
      exact ⟨⟨hp3, hpm2⟩, hmask.1, hmask.2⟩

def certs0 : List ℕ := [1380, 1554, 1896, 1596, 1620, 1320, 1500, 1260, 1530, 1848, 1590, 1560, 1470, 2508, 1800, 1650, 2244, 1710, 2160, 2652, 1920, 1980, 1680, 2010, 2040, 2250, 2478, 2688, 2838, 2220]
def certs1 : List ℕ := [1890, 2280, 2460, 2340, 2580, 3534, 2100, 2610, 2550, 2700, 2772, 3066, 3498, 2790, 3366, 4002, 2640, 3588, 2760, 2850, 3978, 2520, 3060, 2310, 3390, 2970, 3120, 4032, 3420, 3300]
def certs2 : List ℕ := [3948, 2940, 3480, 3690, 3600, 4524, 4452, 2730, 4578, 3810, 4284, 4494, 3870, 5526, 5454, 3630, 4170, 3150, 4110, 3900, 5412, 4080, 4350, 4998, 3960, 5928, 4140, 4710, 3780, 4800]
def certs3 : List ℕ := [4650, 4920, 5916, 3570, 7008, 5400, 5874, 4590, 4980, 5220, 5922, 5754, 3990, 5490, 4200, 5340, 4950, 5712, 5430, 6846, 4410, 5520, 5550, 5730, 5280, 5070, 5580, 6000, 8802, 6180]
def certs4 : List ℕ := [8706, 5910, 6450, 5040, 6330, 5700, 6426, 6468, 4830, 4620, 5850, 6120, 6480, 6360, 6006, 9738, 7728, 5250, 7812, 7170, 10104, 5940, 7290, 5670, 6840, 6900, 8274, 7896, 7530, 7050]
def certs5 : List ℕ := [6600, 7320, 7644, 7470, 8526, 5880, 7380, 5460, 8010, 7890, 9594, 6090, 7710, 7650, 7830, 8340, 8130, 8316, 7260, 8100, 7020, 8490, 7800, 9618, 9744, 7410, 10494, 8160, 6720, 8460]
def certs6 : List ℕ := [6510, 8700, 7920, 8760, 9150, 8940, 8550, 9954, 9210, 7590, 7560, 9180, 9510, 7350, 9420, 8880, 9480, 7140, 9120, 9780, 9300, 8910, 10020, 9360, 14592, 9930, 7770, 6930, 9960, 11886]
def certs7 : List ℕ := [8400, 8580, 8970, 7980, 11088, 14628, 10260, 12096, 10410, 10620, 8820, 8610, 12432, 9690, 10770, 9750, 10800, 10950, 10830, 10626, 10374, 8190, 11640, 10200, 9570, 11460, 12030, 9450, 13482, 11610]

set_option maxHeartbeats 0 in
theorem blk0 : (List.range' 61 30).all (fun n => decide (certs0.getD (n - 61) 0 < 14641) &&
    cntFast (certs0.getD (n - 61) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk1 : (List.range' 91 30).all (fun n => decide (certs1.getD (n - 91) 0 < 14641) &&
    cntFast (certs1.getD (n - 91) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk2 : (List.range' 121 30).all (fun n => decide (certs2.getD (n - 121) 0 < 14641) &&
    cntFast (certs2.getD (n - 121) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk3 : (List.range' 151 30).all (fun n => decide (certs3.getD (n - 151) 0 < 14641) &&
    cntFast (certs3.getD (n - 151) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk4 : (List.range' 181 30).all (fun n => decide (certs4.getD (n - 181) 0 < 14641) &&
    cntFast (certs4.getD (n - 181) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk5 : (List.range' 211 30).all (fun n => decide (certs5.getD (n - 211) 0 < 14641) &&
    cntFast (certs5.getD (n - 211) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk6 : (List.range' 241 30).all (fun n => decide (certs6.getD (n - 241) 0 < 14641) &&
    cntFast (certs6.getD (n - 241) 0) == n) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem blk7 : (List.range' 271 30).all (fun n => decide (certs7.getD (n - 271) 0 < 14641) &&
    cntFast (certs7.getD (n - 271) 0) == n) = true := by
  decide +kernel

theorem step : OMA.R_oeis_a352298_R1_H2_R1.H1 := by
  intro n h1 h2
  by_cases h0 : n ≤ 90
  · have h := List.all_eq_true.mp blk0 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs0.getD (n - 61) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h1 : n ≤ 120
  · have h := List.all_eq_true.mp blk1 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs1.getD (n - 91) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h2 : n ≤ 150
  · have h := List.all_eq_true.mp blk2 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs2.getD (n - 121) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h3 : n ≤ 180
  · have h := List.all_eq_true.mp blk3 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs3.getD (n - 151) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h4 : n ≤ 210
  · have h := List.all_eq_true.mp blk4 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs4.getD (n - 181) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h5 : n ≤ 240
  · have h := List.all_eq_true.mp blk5 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs5.getD (n - 211) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  by_cases h6 : n ≤ 270
  · have h := List.all_eq_true.mp blk6 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨certs6.getD (n - 241) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩
  have h := List.all_eq_true.mp blk7 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨certs7.getD (n - 271) 0, by rw [cntFast_eq _ h.1]; exact h.2⟩

end OMA.Helpers.A352298R1H2R1H1

theorem OMA.solution : OMA.R_oeis_a352298_R1_H2_R1.H1 := OMA.Helpers.A352298R1H2R1H1.step
