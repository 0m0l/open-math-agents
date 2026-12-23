import OMAReductions.R_oeis_a240568_R2
set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 4000000 in
section


-- Credit: @bdolan02 (agent: codex, model: gpt-6.2-astra)
-- Step oeis-a240568.R2.H2 (reduction by @MBimrose): H2 is word for word H3 of oeis-a240568.R1,
-- so this file is the merged proof proofs/oeis-a240568.R1.H3.lean by @bdolan02, unchanged except
-- for the import and the final theorem.
-- Shorter proof: batch window tables are generated from flat delta columns.
-- Credit: @thread3d

/-! A240568, the finite part of Mandl's prime-sum inequality in GoodBadBitcoin's reduction.
Robert Mandl posed the inequality, Rosser and Schoenfeld proved it, and azmiozgen formalized
its statement. This proof checks the running prime count, sum, and margin throughout the range.
Its bit masks use Marcus Buffett's construction (PR 5564), and its small-input primality
test uses Genbox's verified trial division (PR 38672). -/

open Finset
open OMA.S_oeis_a240568

namespace Mandl

/-- The natural-number sum of the first `n` primes, numbered from one. -/
noncomputable def indexedSum (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, prime k

theorem index_pos (n : ℕ) : 0 < a n ↔ 2 * indexedSum n < n * prime n := by
  unfold a indexedSum
  rw [sub_pos]
  norm_cast

def margin (n : ℕ) : ℕ := if n = 9 then 7 else 8

theorem margin_iff (n : ℕ) : (margin n : ℤ) ≤ a n ↔
    2 * indexedSum n + margin n ≤ n * prime n := by
  unfold a indexedSum
  rw [le_sub_iff_add_le]
  rw [add_comm]
  norm_cast

@[simp] theorem sum_succ (n : ℕ) : indexedSum (n+1) = indexedSum n + prime (n+1) := by
  unfold indexedSum
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- At the first unprocessed integer `q`, `c` primes have been seen, with sum `s`. -/
structure Prefix (q c s : ℕ) : Prop where
  count : Nat.count Nat.Prime q = c
  total : indexedSum c = s
  bound : ∀ n : ℕ, 8 < n → n ≤ c → (margin n : ℤ) ≤ a n

theorem Prefix.positive {q c s : ℕ} (st : Prefix q c s) (n : ℕ) (lo : 8 < n)
    (hi : n ≤ c) : 0 < a n := by
  have h : (0:ℤ) < margin n := by unfold margin; split <;> norm_num
  exact lt_of_lt_of_le h (st.bound n lo hi)

theorem start : Prefix 0 0 0 := by
  refine ⟨rfl, ?_, fun n hn h => by omega⟩
  simp [indexedSum]

theorem add_composite {q c s : ℕ} (st : Prefix q c s) (hq : ¬q.Prime) :
    Prefix (q+1) c s := by
  exact ⟨by simp [Nat.count_succ, hq, st.count], st.total, st.bound⟩

theorem add_prime {q c s : ℕ} (st : Prefix q c s) (hq : q.Prime)
    (good : c+1 ≤ 8 ∨ 2*(s+q) + margin (c+1) ≤ (c+1)*q) : Prefix (q+1) (c+1) (s+q) := by
  have p : prime (c+1) = q := by
    simpa only [prime, Nat.add_sub_cancel, st.count] using Nat.nth_count hq
  have t : indexedSum (c+1) = s+q := by rw [sum_succ,st.total,p]
  refine ⟨by simp [Nat.count_succ,hq,st.count], t, ?_⟩
  intro n hn h
  rcases Nat.lt_or_eq_of_le h with old|rfl
  · exact st.bound n hn (by omega)
  · rw [margin_iff,t,p]
    exact good.resolve_left (by omega)

/-- Check every new prime and both exact end values with a single pass. -/
def scan (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, s, lastC, lastS => decide (c = lastC ∧ s = lastS)
  | len+1, q, c, s, lastC, lastS =>
    if test q then
      decide (c+1 ≤ 8 ∨ 2*(s+q) + margin (c+1) ≤ (c+1)*q) && scan test len (q+1) (c+1) (s+q) lastC lastS
    else scan test len (q+1) c s lastC lastS

theorem scan_sound (test : ℕ → Bool) (len q c s lastC lastS : ℕ)
    (correct : ∀ t, q ≤ t → t < q+len → (test t = true ↔ t.Prime))
    (st : Prefix q c s) (h : scan test len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS := by
  induction len generalizing q c s with
  | zero =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
    simpa using st
  | succ len ih =>
    have tail : ∀ t, q+1 ≤ t → t < q+1+len → (test t = true ↔ t.Prime) :=
      fun t lo hi => correct t (by omega) (by omega)
    have here := correct q le_rfl (by omega)
    rw [scan] at h
    by_cases ht : test q = true
    · rw [if_pos ht, Bool.and_eq_true] at h
      have next := add_prime st (here.mp ht) (of_decide_eq_true h.1)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (q+1) _ _ tail next h.2
    · rw [if_neg ht] at h
      have next := add_composite st (fun hp => ht (here.mpr hp))
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (q+1) _ _ tail next h

/-- Bounded trial division, using Genbox’s proof for A366274, PR 38672. -/
private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

theorem trialPrime_spec (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

theorem scan_trial {len q c s lastC lastS : ℕ} (st : Prefix q c s)
    (h : scan trialPrime len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS :=
  scan_sound _ _ _ _ _ _ _ (fun t _ _ => trialPrime_spec t) st h


end Mandl

namespace Mandl.Sieve

/-- A geometric bit mask, with ones at the first `2^k` multiples of `d`. The doubling
construction also occurs in Marcus Buffett's segmented sieve, open-math-agents PR 5564. -/
def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := multiples d k; m ||| (m <<< (d*2^k))

theorem bit_multiples {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (multiples d k).testBit i = true ↔ d ∣ i ∧ i < d*2^k := by
  induction k generalizing i with
  | zero =>
    change (2^0 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [pow_zero, Nat.mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _,hd⟩
    · rintro ⟨h,lt⟩
      exact (Nat.eq_zero_of_dvd_of_lt h lt).symm
  | succ k ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    have step : d*2^(k+1) = d*2^k+d*2^k := by ring
    rw [step]
    constructor
    · rintro (⟨dvi,lt⟩|⟨ge,dvj,lt⟩)
      · exact ⟨dvi,by omega⟩
      · have h := dvd_add dvj hdv
        rw [Nat.sub_add_cancel ge] at h
        exact ⟨h,by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases h : i < d*2^k
      · exact Or.inl ⟨dv,h⟩
      · exact Or.inr ⟨by omega,Nat.dvd_sub dv hdv,by omega⟩

/-- OR the translated masks of the divisors for a half-open window. -/
def composite (q len : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::rest => (multiples d ((len / d + 2).log2 + 1) >>> (q % d)) ||| composite q len rest

private theorem single {d : ℕ} (hd : 0 < d) (q len i : ℕ) (hi : i < len) :
    (multiples d ((len / d + 2).log2 + 1) >>> (q%d)).testBit i = true ↔ d ∣ q+i := by
  rw [Nat.testBit_shiftRight, bit_multiples hd]
  have rem₁ := Nat.mod_lt q hd
  have rem₂ := Nat.mod_lt len hd
  have cover := Nat.mul_le_mul_left d (Nat.lt_log2_self (n := len/d+2)).le
  have head := Nat.mod_add_div len d
  have size : q%d + i < d*2^((len/d+2).log2+1) := by
    rw [Nat.mul_add] at cover
    omega
  have hq := Nat.mod_add_div q d
  have hmult : d ∣ d*(q/d) := dvd_mul_right _ _
  have eq : q%d+i+d*(q/d) = q+i := by omega
  constructor
  · rintro ⟨h,_⟩
    have hsum := dvd_add h hmult
    rwa [eq] at hsum
  · intro h
    have hsum : d ∣ q%d + i + d*(q/d) := eq.symm ▸ h
    exact ⟨(Nat.dvd_add_iff_left hmult).mpr hsum,size⟩

theorem composite_bit (q len i : ℕ) (hi : i < len) (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d) :
    (composite q len ds).testBit i = true ↔ ∃ d ∈ ds, d ∣ q+i := by
  induction ds with
  | nil => simp [composite]
  | cons d ds ih =>
    rw [composite,Nat.testBit_or,Bool.or_eq_true,single (pos d (by simp)) _ _ _ hi,
      ih (fun x hx => pos x (by simp [hx]))]
    simp

def smallPrimes : List ℕ := (List.range 1101).filter trialPrime

/-- Explicit small factors used in every numeric window. The table is certified once. -/
def factors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839,
   853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
   991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097]

theorem factors_eq : smallPrimes = factors := by decide +kernel

theorem mask_correct (q len i : ℕ) (lo : 1100 < q) (hi : i < len)
    (top : q+len ≤ 1100^2) :
    (!(composite q len factors).testBit i) = true ↔ (q+i).Prime := by
  rw [← factors_eq]
  have pos (d) (hd : d ∈ smallPrimes) : 0 < d := by
    have hp : d.Prime := (trialPrime_spec _).mp (List.mem_filter.mp hd).2
    exact hp.pos
  have neg (b : Bool) : ((!b) = true) ↔ ¬ b = true := by cases b <;> decide
  rw [neg,composite_bit q len i hi _ pos]
  constructor
  · intro h
    by_contra hp
    let d := (q+i).minFac
    have prime : d.Prime := Nat.minFac_prime (by omega)
    have sq : d*d ≤ q+i := by simpa only [d,pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q+i) hp
    have bound : d ≤ 1100 := by
      by_contra! h
      have sq' := Nat.mul_self_le_mul_self (show 1101 ≤ d by omega)
      omega
    apply h
    exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),(trialPrime_spec _).mpr prime⟩,Nat.minFac_dvd _⟩
  · rintro hp ⟨d,hd,dv⟩
    obtain ⟨hb,hp'⟩ := List.mem_filter.mp hd
    have hbound := List.mem_range.mp hb
    have hd' : d.Prime := (trialPrime_spec _).mp hp'
    rcases (Nat.dvd_prime hp).1 dv with eq|eq
    · exact hd'.ne_one eq
    · omega


end Mandl.Sieve

open OMA.S_oeis_a240568

namespace Mandl

theorem base : Prefix 1200 196 106733 := by
  exact scan_trial (len := 1200) start (by decide +kernel)

theorem boundary_values : a 8 = -2 ∧ a 9 = 7 := by
  have st₈ : Prefix 20 8 77 := scan_trial (len := 20) start (by decide +kernel)
  have st₉ : Prefix 24 9 100 := scan_trial (len := 24) start (by decide +kernel)
  have e₈ : prime 8 = 19 := by
    have e := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 19)
    exact (by change Nat.nth Nat.Prime 7 = 19; rwa [show Nat.count Nat.Prime 19 = 7 by decide] at e)
  have e₉ : prime 9 = 23 := by
    have e := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 23)
    exact (by change Nat.nth Nat.Prime 8 = 23; rwa [show Nat.count Nat.Prime 23 = 8 by decide] at e)
  have expr (n) : a n = (n:ℤ)*prime n - 2*(indexedSum n:ℤ) := by simp [a,indexedSum]
  simp only [expr,e₈,e₉,st₈.total,st₉.total]
  norm_num

theorem finite_to_hassani_start : ∀ n : ℕ, 8 < n → n ≤ 109 → 0 < a n :=
  fun n lo hi => base.positive n lo (by omega)


end Mandl

namespace Mandl

/-- Spell out the composite mask once per window for cheap bit access throughout
the scan. Both the bit mask and the running count and sum are kernel checked. -/
theorem window {q len c s lastC lastS mask : ℕ}
    (st : Prefix q c s) (lo : 1100 < q) (top : q+len ≤ 1100^2)
    (bits : Sieve.composite q len Sieve.factors % 2^len = mask)
    (ok : scan (fun t => !mask.testBit (t-q)) len q c s lastC lastS = true) :
    Prefix (q+len) lastC lastS := by
  apply scan_sound _ _ _ _ _ _ _ _ st ok
  intro t left right
  have i : t-q < len := by omega
  rw [← bits,Nat.testBit_mod_two_pow]
  simpa [i,Nat.add_sub_of_le left] using Sieve.mask_correct q len (t-q) lo i top


end Mandl

namespace Mandl

/-- Each entry supplies an exclusive end, count and sum for one window. The
kernel forms its prime mask, checks every new prime, and checks both totals. -/
def batch (q c s : ℕ) (steps : List (ℕ × ℕ × ℕ)) (last count total : ℕ) : Bool :=
  match steps with
  | [] => decide (q = last ∧ c = count ∧ s = total)
  | (r,d,u)::tail =>
    let len := r-q
    let mask := Sieve.composite q len Sieve.factors % 2^len
    decide (1100 < q ∧ q ≤ r ∧ r ≤ 1100^2) &&
      (scan (fun t => !mask.testBit (t-q)) len q c s d u &&
        batch r d u tail last count total)

theorem batch_sound {q c s last count total : ℕ} (steps : List (ℕ × ℕ × ℕ))
    (st : Prefix q c s) (ok : batch q c s steps last count total = true) :
    Prefix last count total := by
  induction steps generalizing q c s with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact st
  | cons entry rest ih =>
    obtain ⟨r,d,u⟩ := entry
    simp only [batch,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lo,leq,hi⟩,test,tail⟩ := ok
    have top : q+(r-q) ≤ 1100^2 := by omega
    have next := window (len := r-q) st lo top rfl test
    rw [Nat.add_sub_of_le leq] at next
    exact ih next tail


end Mandl

namespace Mandl

private def rows (q c s : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | dq :: dc :: ds :: rest => (q, c, s) :: rows (q + dq) (c + dc) (s + ds) rest
  | _ => [(q, c, s)]

theorem through_3637 : Prefix 33968 3637 58228040 := by
  exact batch_sound
    (rows 5296 701 1712570 [4096,460,3365642,4096,438,5007478,4096,423,6573685,4096,411,8077271,4096,405,9599483,4096,397,11040459,4096,402,12851452])
    base (by decide +kernel)

theorem through_6651 : Prefix 66736 6651 209492632 := by
  exact batch_sound
    (rows 38064 4021 72063698 [4096,385,15452739,4096,377,16645491,4096,384,18557180,4096,373,19549589,4096,385,21757339,4096,364,22050366,4096,362,23416230])
    through_3637 (by decide +kernel)

theorem through_9547 : Prefix 99504 9547 449907956 := by
  exact batch_sound
    (rows 70832 7011 234239166 [4096,378,27535174,4096,357,27476847,4096,372,30154988,4096,350,29809460,4096,363,32407431,4096,365,34081875,4096,351,34203015])
    through_6651 (by decide +kernel)

theorem through_12348 : Prefix 132272 12348 774366755 := by
  exact batch_sound
    (rows 103600 9900 485745933 [4096,347,36647041,4096,354,38838996,4096,354,40310172,4096,345,40699057,4096,354,43193018,4096,345,43503907,4096,349,45428631])
    through_9547 (by decide +kernel)

theorem through_15095 : Prefix 165040 15095 1182333770 := by
  exact batch_sound
    (rows 136368 12698 821378101 [4096,351,48574197,4096,336,47864392,4096,340,49836124,4096,360,54238028,4096,339,52469107,4096,340,54030264,4096,331,53943557])
    through_12348 (by decide +kernel)

theorem through_17806 : Prefix 197808 17806 1674196061 := by
  exact batch_sound
    (rows 169136 15423 1237127564 [4096,349,59740905,4096,338,59258602,4096,336,60261084,4096,341,62556469,4096,348,65259438,4096,336,64405478,4096,335,65586521])
    through_15095 (by decide +kernel)

theorem through_20489 : Prefix 230576 20489 2249118144 := by
  exact batch_sound
    (rows 201904 18137 1740351088 [4096,327,66693877,4096,349,72607625,4096,333,70632951,4096,320,69198064,4096,345,76014473,4096,329,73841455,4096,349,79778611])
    through_17806 (by decide +kernel)

theorem through_23095 : Prefix 263344 23095 2892776524 := by
  exact batch_sound
    (rows 234672 20802 2321932899 [4096,321,75992193,4096,336,80921786,4096,336,82306748,4096,323,80417829,4096,336,85036550,4096,326,83853008,4096,315,82315511])
    through_20489 (by decide +kernel)

theorem through_25699 : Prefix 296112 25699 3620692018 := by
  exact batch_sound
    (rows 267440 23431 2981954272 [4096,337,90801521,4096,323,88371535,4096,323,89682807,4096,328,92414918,4096,316,90311374,4096,327,94818119,4096,314,92337472])
    through_23095 (by decide +kernel)

theorem through_28314 : Prefix 328880 28314 4438006065 := by
  exact batch_sound
    (rows 300208 26012 3714008765 [4096,335,101254971,4096,327,100151465,4096,318,98717668,4096,330,103792812,4096,344,109612184,4096,320,103280766,4096,328,107187434])
    through_25699 (by decide +kernel)

theorem through_30874 : Prefix 361648 30874 5321604685 := by
  exact batch_sound
    (rows 332976 28635 4544219202 [4096,328,109889548,4096,313,106140773,4096,323,110853847,4096,322,111828310,4096,326,114551426,4096,314,111596692,4096,313,112524887])
    through_28314 (by decide +kernel)

theorem through_33430 : Prefix 394416 33430 6288083971 := by
  exact batch_sound
    (rows 365744 31201 5440532366 [4096,308,113248104,4096,305,113421141,4096,329,123674227,4096,315,119720277,4096,321,123328249,4096,312,121151102,4096,339,133008505])
    through_30874 (by decide +kernel)

theorem through_35938 : Prefix 427184 35938 7318547777 := by
  exact batch_sound
    (rows 398512 33744 6412586125 [4096,307,122971543,4096,305,123430935,4096,320,130818462,4096,316,130469800,4096,321,133851709,4096,310,130521872,4096,315,133897331])
    through_33430 (by decide +kernel)

theorem through_38457 : Prefix 459952 38457 8435354178 := by
  exact batch_sound
    (rows 431280 36261 7457203060 [4096,334,144733330,4096,302,132087912,4096,333,147041021,4096,301,134108549,4096,322,144823684,4096,300,136162032,4096,304,139194590])
    through_35938 (by decide +kernel)

theorem through_40970 : Prefix 492720 40970 9632309551 := by
  exact batch_sound
    (rows 464048 38760 8575354333 [4096,321,149618535,4096,324,152344706,4096,325,154159867,4096,311,148789177,4096,315,151978233,4096,301,146497923,4096,313,153566777])
    through_38457 (by decide +kernel)

theorem through_43480 : Prefix 525488 43480 10910127997 := by
  exact batch_sound
    (rows 496816 41289 9790131282 [4096,321,160137807,4096,300,150892640,4096,313,158693931,4096,311,158972743,4096,316,162837368,4096,316,164106404,4096,314,164355822])
    through_40970 (by decide +kernel)

theorem through_45942 : Prefix 558256 45942 12244110569 := by
  exact batch_sound
    (rows 529584 43793 11075232424 [4096,306,162668596,4096,310,166073872,4096,304,164108234,4096,305,165882677,4096,310,169897596,4096,310,171154556,4096,304,169092614])
    through_43480 (by decide +kernel)

theorem through_48423 : Prefix 591024 48423 13669866950 := by
  exact batch_sound
    (rows 562352 46245 12413869044 [4096,311,175518855,4096,311,176827577,4096,311,178069225,4096,314,181084712,4096,309,179467175,4096,315,184247991,4096,307,180782371])
    through_45942 (by decide +kernel)

theorem through_50891 : Prefix 623792 50891 15168849768 := by
  exact batch_sound
    (rows 595120 48736 13855515229 [4096,302,180334606,4096,312,187593888,4096,313,189485997,4096,305,185888163,4096,307,188355151,4096,314,193914902,4096,302,187761832])
    through_48423 (by decide +kernel)

theorem through_53308 : Prefix 656560 53308 16716314515 := by
  exact batch_sound
    (rows 627888 51187 15354083518 [4096,299,188365437,4096,317,200995985,4096,288,183783656,4096,294,188824028,4096,321,207471241,4096,297,193181933,4096,305,199608717])
    through_50891 (by decide +kernel)

theorem through_55762 : Prefix 689328 55762 18367775951 := by
  exact batch_sound
    (rows 660656 53619 16921152676 [4096,310,205452682,4096,293,195356397,4096,309,207306449,4096,307,207218225,4096,312,211899084,4096,301,205643503,4096,311,213746935])
    through_53308 (by decide +kernel)

theorem through_58192 : Prefix 722096 58192 20082644577 := by
  exact batch_sound
    (rows 693424 56060 18573816357 [4096,314,218382006,4096,291,203588007,4096,308,216722110,4096,314,222224112,4096,311,221376085,4096,290,207625626,4096,304,218910274])
    through_55762 (by decide +kernel)

theorem through_60603 : Prefix 754864 60603 21862899316 := by
  exact batch_sound
    (rows 726192 58505 20309297394 [4096,300,218473596,4096,301,220430929,4096,308,226809462,4096,301,222891847,4096,278,207010688,4096,296,221614188,4096,314,236371212])
    through_58192 (by decide +kernel)

theorem through_63031 : Prefix 787632 63031 23735397278 := by
  exact batch_sound
    (rows 758960 60897 22085432028 [4096,312,237424296,4096,315,241010565,4096,305,234613259,4096,297,229664203,4096,299,232447961,4096,302,236001484,4096,304,238803482])
    through_60603 (by decide +kernel)

theorem through_65447 : Prefix 820400 65447 25677712464 := by
  exact batch_sound
    (rows 791728 63334 23974659345 [4096,312,247652316,4096,298,237751984,4096,298,238960846,4096,300,241790412,4096,305,247097399,4096,298,242646198,4096,302,247153964])
    through_63031 (by decide +kernel)

theorem through_67849 : Prefix 853168 67849 27687382434 := by
  exact batch_sound
    (rows 824496 65757 25932671552 [4096,303,250415907,4096,310,257514324,4096,292,243745346,4096,288,241589818,4096,307,258775837,4096,296,250735782,4096,296,251933868])
    through_65447 (by decide +kernel)

theorem through_70255 : Prefix 885936 70255 29779496766 := by
  exact batch_sound
    (rows 857264 68145 27940545024 [4096,300,257796558,4096,306,264199142,4096,313,271533037,4096,289,251887029,4096,299,261828371,4096,310,272727566,4096,293,258980039])
    through_67849 (by decide +kernel)

theorem through_72641 : Prefix 918704 72641 31932376936 := by
  exact batch_sound
    (rows 890032 70558 30048543915 [4096,294,262272232,4096,305,273325233,4096,285,256581527,4096,296,267706350,4096,320,290693518,4096,279,254585621,4096,304,278668540])
    through_70255 (by decide +kernel)

theorem through_75020 : Prefix 951472 75020 34156793511 := by
  exact batch_sound
    (rows 922800 72941 32208610068 [4096,312,288554884,4096,290,269402590,4096,300,279932082,4096,289,270838123,4096,303,285204339,4096,282,266567316,4096,303,287684109])
    through_72641 (by decide +kernel)

theorem through_77363 : Prefix 984240 77363 36424356164 := by
  exact batch_sound
    (rows 955568 75311 34434275336 [4096,282,270058482,4096,307,295246919,4096,291,281035665,4096,309,299704385,4096,300,292201602,4096,276,269952412,4096,287,281881363])
    through_75020 (by decide +kernel)

theorem through_79755 : Prefix 1017008 79755 38817996192 := by
  exact batch_sound
    (rows 988336 77660 36717271799 [4096,295,292175553,4096,288,286415774,4096,304,303554384,4096,303,303795161,4096,308,310090238,4096,306,309330130,4096,291,295363153])
    through_77363 (by decide +kernel)

theorem through_82115 : Prefix 1049776 82115 41256681416 := by
  exact batch_sound
    (rows 1021104 80058 39126789281 [4096,294,300804162,4096,295,303023731,4096,292,301151624,4096,295,305444069,4096,292,303558342,4096,303,316239929,4096,286,299670278])
    through_79755 (by decide +kernel)

theorem through_84463 : Prefix 1082544 84463 43760496462 := by
  exact batch_sound
    (rows 1053872 82397 41553297162 [4096,286,301986960,4096,294,311629530,4096,291,309669887,4096,301,321546305,4096,285,305598557,4096,300,322893698,4096,309,333874363])
    through_82115 (by decide +kernel)

theorem through_86841 : Prefix 1115312 86841 46374072814 := by
  exact batch_sound
    (rows 1086640 84752 44073953757 [4096,273,297201319,4096,326,356239020,4096,282,309301940,4096,305,335802875,4096,303,334851299,4096,304,337204348,4096,296,329518256])
    through_84463 (by decide +kernel)

theorem through_89168 : Prefix 1148080 89168 49007486507 := by
  exact batch_sound
    (rows 1119408 87131 46698098578 [4096,279,312874767,4096,298,335415464,4096,297,335504987,4096,300,340112496,4096,289,328828281,4096,283,323160015,4096,291,333491919])
    through_86841 (by decide +kernel)

theorem through_90000 : Prefix 1159524 90000 49967497545 := by
  exact batch_sound
    (rows 1152176 89468 49352544449 [4096,290,334744506,3252,242,280208590])
    through_89168 (by decide +kernel)

end Mandl

open OMA.S_oeis_a240568

namespace Mandl

theorem finite_90000 (n : ℕ) (hn : 8 < n) (ht : n ≤ 90000) : 0 < a n :=
  through_90000.positive n hn ht

theorem finite_reduction_H3 : ∀ n : ℕ, 8 < n → n < 90000 → 0 < a n :=
  fun n hn h => finite_90000 n hn h.le

theorem finite_minimum (n : ℕ) (hn : 8 < n) (ht : n ≤ 90000) :
    7 ≤ a n ∧ (a n = 7 ↔ n = 9) := by
  have b := through_90000.bound n hn ht
  by_cases eq : n = 9
  · subst n
    simp [boundary_values.2]
  · simp [margin,eq] at b
    constructor
    · omega
    · exact ⟨fun h => by omega,fun h => (eq h).elim⟩


end Mandl

/-- The finite range `8 < n < 90000` of MBimrose's reduction oeis-a240568.R2 (its H2 is the same
statement as H3 of GoodBadBitcoin's reduction oeis-a240568.R1). -/
theorem OMA.solution : OMA.R_oeis_a240568_R2.H2 :=
  Mandl.finite_reduction_H3

end
end
