import OMAReductions.R_mo_509519_R1

-- Step mo-509519.R1.H1: hypothesis H1 of reduction mo-509519.R1
-- Credit: @apullin

open OMA.S_mo_509519

namespace RecordGapAudit

-- A composite below (k+1)^2 has a prime divisor at most k.
theorem prime_iff_coprime_factorial {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n)
    (hbound : n < (k + 1) ^ 2) : Nat.Prime n ↔ n.Coprime k.factorial := by
  refine ⟨fun hp => hp.coprime_factorial_of_lt hkn, fun hc => ?_⟩
  by_contra hp
  have hfac : n.minFac ≤ k := by
    by_contra! h
    have hsq : (k + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
    exact (not_le_of_gt hbound) (hsq.trans (Nat.minFac_sq_le_self (by omega) hp))
  have hd : n.minFac ∣ 1 := by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hfac)
  have hprime := Nat.minFac_prime (n := n) (by omega)
  exact hprime.ne_one (Nat.dvd_one.mp hd)

private def bigFactorial : ℕ := 228899746017910232114933690529555743502759130831940279174579737428215618606232057158915011310224424298630000943619353465094919014819474892103028399500750887936357373785907800519816101283768198080462675022926218255889939361916790996117310831238532981176371313004138397715962697117705131315082850911921729498202026766984080923443167873199185244441890418098930730463031745773232532987039160463572147422912663713636023304905128435470198096892551673523719179621110831919466125920963186231717211640527608296146965803152884289551850054291889176084740764997510553516039510642863526370578934527712879968256000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
private theorem bigFactorial_eq : bigFactorial = Nat.factorial 324 := by rfl

def primeBit (n : ℕ) : Bool :=
  if n ≤ 4 then n == 2 || n == 3
  else if n ≤ 24 then Nat.gcd n 24 == 1
  else if n ≤ 324 then Nat.gcd n 6402373705728000 == 1
  else Nat.gcd n bigFactorial == 1

theorem primeBit_spec {n : ℕ} (hn : n < 105625) : primeBit n = true ↔ Nat.Prime n := by
  unfold primeBit
  split
  · interval_cases n <;> decide
  · split
    · rw [beq_iff_eq]
      exact (prime_iff_coprime_factorial (k := 4) (by omega) (by omega) (by omega)).symm
    · split
      · rw [beq_iff_eq]
        exact (prime_iff_coprime_factorial (k := 18) (by omega) (by omega) (by omega)).symm
      · rw [beq_iff_eq, bigFactorial_eq]
        exact (prime_iff_coprime_factorial (k := 324) (by omega) (by omega) (by omega)).symm

structure ScanState where
  count : ℕ
  last : ℕ
  largest : ℕ
  lastRecord : Bool
  clean : Bool
  deriving DecidableEq

def ScanState.empty : ScanState := ⟨0, 0, 0, false, true⟩

def ScanState.push (s : ScanState) (p : ℕ) : ScanState :=
  if s.count = 0 then ⟨1, p, 0, false, s.clean⟩
  else
    let d := p - s.last
    let recd := Nat.blt s.largest d
    ⟨s.count + 1, p, max s.largest d, recd,
      s.clean && !(Nat.blt 3 s.count && s.lastRecord && recd)⟩

-- This version reads the mathematical sequence of primes instead of testing integers.
noncomputable def primeScan : ℕ → ScanState
  | 0 => ScanState.empty
  | k + 1 => (primeScan k).push (Nat.nth Nat.Prime k)

-- Past 2, test only odd candidates.
def scanOdds (start : ℕ) (s : ScanState) : ℕ → ScanState
  | 0 => s
  | fuel + 1 =>
    let n := start + 2 * fuel
    let t := scanOdds start s fuel
    if primeBit n then t.push n else t

theorem scanOdds_spec {start fuel : ℕ} (hs : 3 ≤ start) (ho : start % 2 = 1)
    (h : start + 2 * fuel ≤ 105625) :
    scanOdds start (primeScan (Nat.count Nat.Prime start)) fuel =
      primeScan (Nat.count Nat.Prime (start + 2 * fuel)) := by
  induction fuel with
  | zero => simp [scanOdds]
  | succ fuel ih =>
    have hb : start + 2 * fuel < 105625 := by omega
    have hEven : ¬ Nat.Prime (start + 2 * fuel + 1) := by
      intro hp
      exact (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega)
        (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    rw [scanOdds, ih (by omega), show start + 2 * (fuel + 1) = start + 2 * fuel + 1 + 1
      by omega, Nat.count_succ, if_neg hEven, Nat.add_zero, Nat.count_succ]
    by_cases hp : Nat.Prime (start + 2 * fuel)
    · rw [if_pos ((primeBit_spec hb).mpr hp), if_pos hp, primeScan, Nat.nth_count hp]
    · have hf : primeBit (start + 2 * fuel) ≠ true := mt (primeBit_spec hb).mp hp
      rw [if_neg hf, if_neg hp, Nat.add_zero]

-- Each checkpoint is verified from its predecessor, including the entire scan state.
def checkBlocks (a : ℕ) (s : ScanState) : List (ℕ × ScanState) → Bool
  | [] => true
  | (b, t) :: ts =>
    decide (a ≤ b ∧ b ≤ 105625 ∧ b % 2 = 1) &&
    decide (scanOdds a s ((b - a) / 2) = t) && checkBlocks b t ts

theorem checkBlocks_sound {a : ℕ} {s : ScanState} {ts : List (ℕ × ScanState)}
    (ha : 3 ≤ a) (ho : a % 2 = 1) (hs : s = primeScan (Nat.count Nat.Prime a))
    (hc : checkBlocks a s ts = true) {b : ℕ} {t : ScanState} (hm : (b, t) ∈ ts) :
    t = primeScan (Nat.count Nat.Prime b) := by
  induction ts generalizing a s with
  | nil => simp at hm
  | cons hd ts ih =>
    obtain ⟨c, u⟩ := hd
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hac, hcb, hoc⟩, hsu⟩, hrest⟩ := hc
    have heq : a + 2 * ((c - a) / 2) = c := by omega
    have hu : u = primeScan (Nat.count Nat.Prime c) := by
      rw [← hsu, hs, scanOdds_spec ha ho (by omega), heq]
    rcases List.mem_cons.mp hm with h | h
    · cases h
      exact hu
    · exact ih (ha.trans hac) hoc hu hrest h

noncomputable def largestBefore : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (largestBefore i) (gap i)

theorem largestBefore_lt {i d : ℕ} (hd : 0 < d) :
    largestBefore i < d ↔ ∀ j < i, gap j < d := by
  induction i with
  | zero => simpa [largestBefore] using hd
  | succ i ih =>
    rw [largestBefore, max_lt_iff, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact h₁ _ h
      · exact h₂
    · intro h
      exact ⟨fun j hj => h j (by omega), h i (by omega)⟩

theorem primeScan_count (k : ℕ) : (primeScan k).count = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [primeScan]
    unfold ScanState.push
    rw [ih]
    split <;> simp_all

theorem primeScan_last (k : ℕ) : (primeScan (k + 1)).last = Nat.nth Nat.Prime k := by
  rw [primeScan]
  unfold ScanState.push
  split <;> rfl

theorem primeScan_largest (i : ℕ) : (primeScan (i + 1)).largest = largestBefore i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [primeScan]
    unfold ScanState.push
    rw [if_neg (by rw [primeScan_count]; omega)]
    change max (primeScan (i + 1)).largest
      (Nat.nth Nat.Prime (i + 1) - (primeScan (i + 1)).last) = largestBefore (i + 1)
    rw [primeScan_last, ih]
    rfl

theorem primeScan_record (i : ℕ) : (primeScan (i + 2)).lastRecord = true ↔ IsRecord i := by
  rw [show i + 2 = (i + 1) + 1 by omega, primeScan]
  unfold ScanState.push
  rw [if_neg (by rw [primeScan_count]; omega)]
  change Nat.blt (primeScan (i + 1)).largest
    (Nat.nth Nat.Prime (i + 1) - (primeScan (i + 1)).last) = true ↔ IsRecord i
  rw [primeScan_last, primeScan_largest, Nat.blt_eq]
  apply largestBefore_lt
  exact Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega))

theorem primeScan_clean_succ {k : ℕ} (h : (primeScan (k + 1)).clean = true) :
    (primeScan k).clean = true := by
  rw [primeScan] at h
  unfold ScanState.push at h
  split at h
  · exact h
  · exact (Bool.and_eq_true_iff.mp h).1

theorem primeScan_clean_of_le {j k : ℕ} (hj : j ≤ k) (h : (primeScan k).clean = true) :
    (primeScan j).clean = true := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih (primeScan_clean_succ h)

theorem primeScan_no_pair {i : ℕ} (hi : 2 ≤ i) (hc : (primeScan (i + 3)).clean = true) :
    ¬ (IsRecord i ∧ IsRecord (i + 1)) := by
  rintro ⟨ha, hb⟩
  have ha' := (primeScan_record i).mpr ha
  have hb' := (primeScan_record (i + 1)).mpr hb
  rw [show i + 3 = (i + 2) + 1 by omega, primeScan] at hc hb'
  unfold ScanState.push at hc hb'
  rw [if_neg (by rw [primeScan_count]; omega)] at hc hb'
  change Nat.blt (primeScan (i + 2)).largest
    (Nat.nth Nat.Prime (i + 2) - (primeScan (i + 2)).last) = true at hb'
  have ht : Nat.blt 3 (primeScan (i + 2)).count = true := by
    rw [primeScan_count, Nat.blt_eq]
    omega
  simp [ha', ht, hb'] at hc

theorem two_le_of_nth_prime_gt_three {i : ℕ} (hi : 3 < Nat.nth Nat.Prime i) :
    2 ≤ i := by
  by_contra! h
  interval_cases i <;> simp at hi


-- The initial state includes 2. Each row gives the state strictly below the cutoff.
private def initial : ScanState := ⟨1, 2, 0, false, true⟩

private theorem initial_eq : initial = primeScan (Nat.count Nat.Prime 3) := by
  rw [show Nat.count Nat.Prime 3 = 1 by decide, primeScan]
  simp [initial, primeScan, ScanState.push, ScanState.empty]

private def checkpoints : List (ℕ × ScanState) :=
  [
    (2003, ⟨303, 1999, 34, false, true⟩),
    (4003, ⟨551, 4001, 34, false, true⟩),
    (6003, ⟨783, 5987, 34, false, true⟩),
    (8003, ⟨1007, 7993, 34, false, true⟩),
    (10003, ⟨1229, 9973, 36, false, true⟩),
    (12003, ⟨1438, 11987, 36, false, true⟩),
    (14003, ⟨1652, 13999, 36, false, true⟩),
    (16003, ⟨1863, 16001, 44, false, true⟩),
    (18003, ⟨2064, 17989, 44, false, true⟩),
    (20003, ⟨2262, 19997, 52, false, true⟩),
    (22003, ⟨2464, 21997, 52, false, true⟩),
    (24003, ⟨2669, 24001, 52, false, true⟩),
    (26003, ⟨2860, 25999, 52, false, true⟩),
    (28003, ⟨3056, 28001, 52, false, true⟩),
    (30003, ⟨3245, 29989, 52, false, true⟩),
    (32003, ⟨3432, 31991, 72, false, true⟩),
    (34003, ⟨3638, 33997, 72, false, true⟩),
    (36003, ⟨3824, 35999, 72, false, true⟩),
    (38003, ⟨4017, 37997, 72, false, true⟩),
    (40003, ⟨4203, 39989, 72, false, true⟩),
    (42003, ⟨4392, 41999, 72, false, true⟩),
    (44003, ⟨4579, 43997, 72, false, true⟩),
    (46003, ⟨4761, 45989, 72, false, true⟩),
    (48003, ⟨4946, 47981, 72, false, true⟩),
    (50003, ⟨5133, 49999, 72, false, true⟩),
    (52003, ⟨5319, 51991, 72, false, true⟩),
    (54003, ⟨5501, 54001, 72, false, true⟩),
    (56003, ⟨5683, 55997, 72, false, true⟩),
    (58003, ⟨5873, 57991, 72, false, true⟩),
    (60003, ⟨6057, 59999, 72, false, true⟩),
    (62003, ⟨6232, 61991, 72, false, true⟩),
    (64003, ⟨6413, 63997, 72, false, true⟩),
    (66003, ⟨6591, 65993, 72, false, true⟩),
    (68003, ⟨6774, 67993, 72, false, true⟩),
    (70003, ⟨6936, 70001, 72, false, true⟩),
    (72003, ⟨7128, 71999, 72, false, true⟩),
    (74003, ⟨7301, 73999, 72, false, true⟩),
    (76003, ⟨7485, 76001, 72, false, true⟩),
    (78003, ⟨7662, 77999, 72, false, true⟩),
    (80003, ⟨7837, 79999, 72, false, true⟩),
    (82003, ⟨8017, 81973, 72, false, true⟩),
    (84003, ⟨8190, 83987, 72, false, true⟩),
    (86003, ⟨8362, 85999, 72, false, true⟩),
    (88003, ⟨8544, 88001, 72, false, true⟩),
    (90003, ⟨8714, 90001, 72, false, true⟩),
    (92003, ⟨8887, 91997, 72, false, true⟩),
    (94003, ⟨9070, 93997, 72, false, true⟩),
    (96003, ⟨9253, 96001, 72, false, true⟩),
    (98003, ⟨9418, 97987, 72, false, true⟩),
    (100003, ⟨9592, 99991, 72, false, true⟩),
    (102003, ⟨9767, 102001, 72, false, true⟩),
    (104003, ⟨9933, 103997, 72, false, true⟩),
    (104761, ⟨10002, 104759, 72, false, true⟩)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certified : checkBlocks 3 initial checkpoints = true := by
  decide +kernel

private theorem cleanPrefix : (primeScan 10002).clean = true := by
  have h := checkBlocks_sound (by decide) (by decide) initial_eq certified
    (b := 104761) (t := ⟨10002, 104759, 72, false, true⟩) (by decide +kernel)
  have hc := congrArg ScanState.count h
  change 10002 = (primeScan (Nat.count Nat.Prime 104761)).count at hc
  rw [primeScan_count] at hc
  rw [← hc] at h
  rw [← h]

end RecordGapAudit

theorem OMA.solution : OMA.R_mo_509519_R1.H1 := by
  intro i hi hp
  apply RecordGapAudit.primeScan_no_pair (RecordGapAudit.two_le_of_nth_prime_gt_three hp)
  exact RecordGapAudit.primeScan_clean_of_le (by omega) RecordGapAudit.cleanPrefix
