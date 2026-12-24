import OMAReductions.R_oeis_a072217_R1

-- Credit: @sturdy4days
-- Uses: #820207, #821829, #822995 (prior computations and orbit arguments by @1-13rm0d).
/-!
# Reverse-and-add maximality through six digits

The first iterate of an n-digit number depends only on the sums of opposite
digits and, at odd lengths, its middle digit. The six tables index 9, 18, 180,
342, 3420 and 6498 possibilities respectively. Each entry certifies a palindrome
within the claimed bound or an intersection with a listed seed orbit before the
bound. A second check certifies that none of these 173 seeds has an early hit.
Thus the original bounds through length six are equivalent to nontermination
on those seeds. Lengths seven through eighteen remain in the second hypothesis.

The computed counts of 74 and 173 seeds through five and six digits were
reported in desk note #820207. The finite classification, the orbit intersections
and the converse implication are formalized below.
-/

namespace OMA.R_oeis_a072217_R1_H2_R1
open OMA.S_oeis_a072217

/-- These 173 seeds avoid palindromes after every positive number of steps. -/
def H1 : Prop := ∀ w ∈ ([196,879,1997,7059,9999,17190,19591,10933,10843,10553,10563,10663,10963,10583,10783,19792,10883,10983,12393,13393,15393,19793,19893,10715,10735,10965,10585,10785,10985,14995,10577,10977,10787,13097,13197,12797,10638,15297,15597,10668,12898,10969,20459,30929,30959,30389,30979,30399,40429,40069,50569,50579,60659,60289,59299,60489,60689,70949,70559,70379,80439,80049,80639,80059,80649,80069,80269,80669,80489,90379,90579,89099,89899,99999,109980,109921,150790,109951,177990,190490,190590,160891,181991,109913,109923,109963,119993,130693,140693,139993,150593,150793,157993,179993,103905,104905,119994,130494,105925,139994,107985,108985,130295,130495,129995,150195,150595,150695,108936,149995,104956,106976,108976,103986,104907,108907,101917,105917,107917,103927,104927,150096,103937,104947,108947,107967,109967,103908,109908,102918,125997,106918,150297,150397,150597,106938,101948,104958,101968,105968,107968,108978,190997,190699,199999,300709,300929,290699,399999,490299,490399,490499,499999,590899,700509,700909,700949,690399,700699,700899,790199,790499,790699,890399,890499,890699,890799,990099,990299,990499,990699,990899,999999] : List ℕ), ∀ j, ¬ IsPal (step^[j] (step w))

/-- The original upper bounds for digit lengths seven through eighteen. -/
def H2 : Prop :=
  ∀ n, 7 ≤ n → n ≤ 18 → ∀ N k, (Nat.digits 10 N).length = n → TakesSteps N k → k ≤ a n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a084015.lean#L130-L135 (via LTS Wiki)
theorem digits_getLast?_ne_zero (P : ℕ) (hP : 0 < P) :
    (Nat.digits 10 P).getLast? ≠ some 0 := by
  have hne : Nat.digits 10 P ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hP.ne'
  have hg := Nat.getLast_digit_ne_zero 10 hP.ne'
  rw [List.getLast?_eq_some_getLast hne]
  simp [hg]

private theorem decodePair (a b r : ℕ) (hb : b < r) :
    (a * r + b) / r = a ∧ (a * r + b) % r = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Every first step on at most six decimal digits is in the indicated finite table. -/
private theorem firstValue_complete :
    let classCount : ℕ → ℕ := fun n => match n with
      | 1 => 9
      | 2 => 18
      | 3 => 180
      | 4 => 342
      | 5 => 3420
      | 6 => 6498
      | _ => 0
    let firstValue : ℕ → ℕ → ℕ := fun n i => match n with
      | 1 => 2 * (i + 1)
      | 2 => 11 * (i + 1)
      | 3 => 101 * (i / 10 + 1) + 20 * (i % 10)
      | 4 => 1001 * (i / 19 + 1) + 110 * (i % 19)
      | 5 => 10001 * (i / 190 + 1) + 1010 * ((i / 10) % 19) + 200 * (i % 10)
      | 6 => 100001 * (i / 361 + 1) + 10010 * ((i / 19) % 19) + 1100 * (i % 19)
      | _ => 0
    ∀ n N : ℕ, 1 ≤ n → n ≤ 6 → (Nat.digits 10 N).length = n →
      ∃ i < classCount n, step N = firstValue n i := by
  intro classCount firstValue n N hn hn' hN
  have hpos : 0 < N := by
    by_contra! h
    have : N = 0 := by omega
    simp [this] at hN
    omega
  have hbound : ∀ d ∈ Nat.digits 10 N, d < 10 :=
    fun _ hd => Nat.digits_lt_base (by decide) hd
  have hl := digits_getLast?_ne_zero N hpos
  have hv := Nat.ofDigits_digits 10 N
  unfold step
  generalize hd : Nat.digits 10 N = L at hN hbound hl hv ⊢
  clear hd hpos
  subst n
  subst N
  rcases L with _ | ⟨a, L⟩
  · simp at hn
  rcases L with _ | ⟨b, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hlead : a ≠ 0 := fun h => hl (congrArg some h)
    have hs : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
    have hindex : a - 1 < 9 := by omega
    refine ⟨a - 1, hindex, ?_⟩
    simp [firstValue, Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  rcases L with _ | ⟨c, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hb : b < 10 := hbound _ (by simp)
    have hlead : b ≠ 0 := fun h => hl (congrArg some h)
    have hs : (a + b) - 1 + 1 = (a + b) := Nat.sub_add_cancel (by omega)
    have hindex : a + b - 1 < 18 := by omega
    refine ⟨a + b - 1, hindex, ?_⟩
    simp [firstValue, Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  rcases L with _ | ⟨d, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hb : b < 10 := hbound _ (by simp)
    have hc : c < 10 := hbound _ (by simp)
    have hlead : c ≠ 0 := fun h => hl (congrArg some h)
    have hs : (a + c) - 1 + 1 = (a + c) := Nat.sub_add_cancel (by omega)
    have hindex : (a + c - 1) * 10 + b < 180 := by omega
    obtain ⟨hdiv, hmod⟩ := decodePair (a + c - 1) b 10 (by omega)
    refine ⟨(a + c - 1) * 10 + b, hindex, ?_⟩
    simp only [List.length_cons, List.length_nil, firstValue, hdiv, hmod]
    simp [Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  rcases L with _ | ⟨e, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hb : b < 10 := hbound _ (by simp)
    have hc : c < 10 := hbound _ (by simp)
    have hd : d < 10 := hbound _ (by simp)
    have hlead : d ≠ 0 := fun h => hl (congrArg some h)
    have hs : (a + d) - 1 + 1 = (a + d) := Nat.sub_add_cancel (by omega)
    have hindex : (a + d - 1) * 19 + (b + c) < 342 := by omega
    obtain ⟨hdiv, hmod⟩ := decodePair (a + d - 1) (b + c) 19 (by omega)
    refine ⟨(a + d - 1) * 19 + (b + c), hindex, ?_⟩
    simp only [List.length_cons, List.length_nil, firstValue, hdiv, hmod]
    simp [Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  rcases L with _ | ⟨f, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hb : b < 10 := hbound _ (by simp)
    have hc : c < 10 := hbound _ (by simp)
    have hd : d < 10 := hbound _ (by simp)
    have he : e < 10 := hbound _ (by simp)
    have hlead : e ≠ 0 := fun h => hl (congrArg some h)
    have hs : (a + e) - 1 + 1 = (a + e) := Nat.sub_add_cancel (by omega)
    have hindex : ((a + e - 1) * 19 + (b + d)) * 10 + c < 3420 := by omega
    obtain ⟨htop, hmid⟩ := decodePair (a + e - 1) (b + d) 19 (by omega)
    obtain ⟨hdiv, hmod⟩ := decodePair ((a + e - 1) * 19 + (b + d)) c 10 (by omega)
    have houter : (((a + e - 1) * 19 + (b + d)) * 10 + c) / 190 = (a + e - 1) := by
      change (((a + e - 1) * 19 + (b + d)) * 10 + c) / (10 * 19) = _
      rw [← Nat.div_div_eq_div_mul, hdiv, htop]
    refine ⟨((a + e - 1) * 19 + (b + d)) * 10 + c, hindex, ?_⟩
    simp only [List.length_cons, List.length_nil, firstValue, houter, hdiv, hmid, hmod]
    simp [Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  rcases L with _ | ⟨g, L⟩
  · have ha : a < 10 := hbound _ (by simp)
    have hb : b < 10 := hbound _ (by simp)
    have hc : c < 10 := hbound _ (by simp)
    have hd : d < 10 := hbound _ (by simp)
    have he : e < 10 := hbound _ (by simp)
    have hf : f < 10 := hbound _ (by simp)
    have hlead : f ≠ 0 := fun h => hl (congrArg some h)
    have hs : (a + f) - 1 + 1 = (a + f) := Nat.sub_add_cancel (by omega)
    have hindex : ((a + f - 1) * 19 + (b + e)) * 19 + (c + d) < 6498 := by omega
    obtain ⟨htop, hmid⟩ := decodePair (a + f - 1) (b + e) 19 (by omega)
    obtain ⟨hdiv, hmod⟩ := decodePair ((a + f - 1) * 19 + (b + e)) (c + d) 19 (by omega)
    have houter : (((a + f - 1) * 19 + (b + e)) * 19 + (c + d)) / 361 = (a + f - 1) := by
      change (((a + f - 1) * 19 + (b + e)) * 19 + (c + d)) / (19 * 19) = _
      rw [← Nat.div_div_eq_div_mul, hdiv, htop]
    refine ⟨((a + f - 1) * 19 + (b + e)) * 19 + (c + d), hindex, ?_⟩
    simp only [List.length_cons, List.length_nil, firstValue, houter, hdiv, hmid, hmod]
    simp [Nat.ofDigits_cons, List.reverse_cons, hs]
    ring
  simp only [List.length_cons] at hn'
  omega


section TableChecks

variable {revAcc : ℕ → ℕ → ℕ → ℕ} (eqrevAcc : revAcc = 
  Nat.rec (fun _ z => z) (fun _ prev m z =>
      if m = 0 then z else prev (m / 10) (10 * z + m % 10)))
variable {fuel : ℕ → ℕ} (eqfuel : fuel = fun m => if m < 10^9 then 9 else if m < 10^18 then 18 else if m < 10^32 then 32 else if m < 10^64 then 64 else m)
variable {rev : ℕ → ℕ} (eqrev : rev = fun m => revAcc (fuel m) m 0)
variable {run : ℕ → ℕ → ℕ} (eqrun : run = Nat.rec id (fun _ prev m => prev (m + rev m)))
variable {firstValue : ℕ → ℕ → ℕ} (eqfirstValue : firstValue = 
  fun n i => match n with
      | 1 => 2 * (i + 1)
      | 2 => 11 * (i + 1)
      | 3 => 101 * (i / 10 + 1) + 20 * (i % 10)
      | 4 => 1001 * (i / 19 + 1) + 110 * (i % 19)
      | 5 => 10001 * (i / 190 + 1) + 1010 * ((i / 10) % 19) + 200 * (i % 10)
      | 6 => 100001 * (i / 361 + 1) + 10010 * ((i / 19) % 19) + 1100 * (i % 19)
      | _ => 0)
variable {seeds : List ℕ} (eqseeds : seeds = [196,879,1997,7059,9999,17190,19591,10933,10843,10553,10563,10663,10963,10583,10783,19792,10883,10983,12393,13393,15393,19793,19893,10715,10735,10965,10585,10785,10985,14995,10577,10977,10787,13097,13197,12797,10638,15297,15597,10668,12898,10969,20459,30929,30959,30389,30979,30399,40429,40069,50569,50579,60659,60289,59299,60489,60689,70949,70559,70379,80439,80049,80639,80059,80649,80069,80269,80669,80489,90379,90579,89099,89899,99999,109980,109921,150790,109951,177990,190490,190590,160891,181991,109913,109923,109963,119993,130693,140693,139993,150593,150793,157993,179993,103905,104905,119994,130494,105925,139994,107985,108985,130295,130495,129995,150195,150595,150695,108936,149995,104956,106976,108976,103986,104907,108907,101917,105917,107917,103927,104927,150096,103937,104947,108947,107967,109967,103908,109908,102918,125997,106918,150297,150397,150597,106938,101948,104958,101968,105968,107968,108978,190997,190699,199999,300709,300929,290699,399999,490299,490399,490499,499999,590899,700509,700909,700949,690399,700699,700899,790199,790499,790699,890399,890499,890699,890799,990099,990299,990499,990699,990899,999999])
variable {checkCode : ℕ → ℕ → ℕ → Bool} (eqcheckCode : checkCode = 
  fun b s code => if code < 64 then decide (code < b) && (rev (run code s) == run code s) else
        let t := code - 64
        let i := t / 256
        let u := t / 16 % 16
        let v := t % 16
        let w := seeds.getD i 0
        decide (i < seeds.length) && decide (u < b) && (run u s == run v (w + rev w)))
variable {checkChunk : ℕ → ℕ → List ℕ → Bool} (eqcheckChunk : checkChunk = 
  fun n start codes => (List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun code _ prev i =>
        checkCode (a n) (firstValue n i) code && prev (i+1)) codes) start)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert1from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 1 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 9 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  exact sound 0 [0,0,0,0,1,1,1,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert2from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 2 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 18 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  exact sound 0 [0,0,0,0,0,0,0,0,0,1,0,1,1,2,3,5,23,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert3from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 3 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 180 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 116) (sound 0 [0,0,0,0,0,1,1,1,2,6,0,0,0,0,0,1,1,1,3,3,0,0,0,0,0,1,1,1,5,3,0,0,0,0,0,1,1,1,3,7,0,0,0,0,0,1,2,3,2,2,0,0,0,0,0,2,2,3,2,3,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 52) (sound 64 [0,2,4,4,2,64,0,0,0,0,0,2,10,14,22,6,0,0,0,0,0,2,2,2,6,4,1,1,1,1,1,1,1,1,1,2,0,1,1,1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,2,2,1,1,1,2,2,1,1,1] (by decide +kernel))
  exact sound 128 [2,2,1,1,1,3,4,1,1,3,7,3,1,1,3,4,3,1,1,3,65,3,1,1,3,16,3,1,3,5,3,5,1,3,9,3,13,1,21,320,5,16,1,3,4,3,7,3,3,3,18,15] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert4from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 4 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 0 [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,4,4,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,4,2,13,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,16,3,6,0,0,0,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 64 [0,0,0,1,1,1,1,1,3,4,3,7,0,0,0,0,0,0,0,0,0,0,2,2,6,3,2,1,2,12,6,0,0,0,0,0,0,0,0,0,0,2,2,3,66,2,2,2,3,7,0,0,0,0,0,0,0,0,0,0,2,2,4,15] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 128 [2,2,4,5,4,0,0,0,0,0,0,0,0,0,0,2,20,8,321,2,4,12,15,576,0,0,0,0,0,0,0,0,0,0,2,2,2,3,2,2,17,6,14,1,1,1,1,1,3,5,5,3,1,1,1,1,1,3,5,5,3,6,0,1] (by decide +kernel))
  exact sound 192 [1,1,1,5,11,2,5,1,1,0,1,1,5,11,2,5,8,1,1,1,1,1,4,2,4,6,1,1,1,1,1,4,2,4,6,4,1,1,1,1,1,2,2,67,6,1,1,1,1,1,2,2,84,6,6,1,1,1,1,1,3,3,3,4] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert4from256 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 4 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 256 86 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 22) (sound 256 [1,1,1,1,1,3,3,3,4,3,1,1,1,1,3,3,4,14,3,1,1,1,1,3,3,4,14,3,19,1,1,1,3,12,832,10,3,3,1,1,1,3,12,849,10,3,3,12,1,1,3,19,11,7,14,322,594,1,1,3,19,11,7,14] (by decide +kernel))
  exact sound 320 [339,577,5,1,3,6,10,3,9,7,3,7,1,3,6,10,3,9,7,3,7,1088] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 0 [0,0,0,0,0,1,1,1,2,3,0,0,0,0,0,1,1,1,2,5,0,0,0,0,0,1,1,1,7,3,0,0,0,0,0,1,1,1,5,12,0,0,0,0,0,1,1,1,2,5,0,0,0,0,0,2,4,8,2,8,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 64 [0,2,4,6,2,8,0,0,0,0,0,4,4,5,4,4,0,0,0,0,0,7,5,4,4,4,0,0,0,0,0,1,1,1,2,6,1,1,2,2,4,1,1,2,2,5,1,1,2,2,4,1,1,2,2,4,1,1,2,2,4,1,1,4] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 128 [20,4,1,1,9,9,5,1,1,4,9,4,1,1,4,5,5,1,1,2,2,4,2,4,2,4,6,2,10,2,12,6,2,1344,2,4,4,2,8,2,6,8,2,7,2,6,4,4,4,4,4,13,6,6,7,13,7,14,4,4,4,13,0,0] (by decide +kernel))
  exact sound 192 [0,0,0,1,1,1,2,11,0,0,0,0,0,1,1,1,2,54,0,0,0,0,0,1,1,1,389,26,0,0,0,0,0,1,1,1,4,10,0,0,0,0,0,1,1,1,2,6,0,0,0,0,0,2,6,10,2,10,0,0,0,0,0,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from256 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 256 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 256 [15,7,2,6,0,0,0,0,0,4,4,4,11,27,0,0,0,0,0,6,10,6,4,4,0,0,0,0,0,1,1,1,4,3,1,1,3,3,3,1,1,3,4,4,1,1,3,7,7,1,1,3,7,7,1,1,4,12,3,1,1,3,4,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 320 [1,1,3,7,5,1,1,3,7,7,1,1,3,5,5,1,1,4,39,3,3,3,3,3,4,3,3,3,3,23,5,3,3,3,7,9,7,3,3,14,6,4,4,3,3,3,3,3,3,4,3,3,3,3,9,1600,8,3,3,7,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 384 [0,1,1,1,3,3,0,0,0,0,0,1,1,1,4,4,0,0,0,0,0,1,1,1,3,3,0,0,0,0,0,1,1,1,4,3,0,0,0,0,0,1,1,1,4,3,0,0,0,0,0,3,3,19,3,3,0,0,0,0,0,8,13,8] (by decide +kernel))
  exact sound 448 [4,4,0,0,0,0,0,3,3,8,3,3,0,0,0,0,0,3,3,4,4,4,0,0,0,0,0,1,1,1,5,3,1,1,3,3,3,1,1,3,10,5,1,1,4,9,11,1,1,11,5,5,1,1,6,1345,3,1,1,3,5,3,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from512 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 512 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 512 [3,7,11,1,1,5,5,7,1,1,13,6,9,1,1,5,21,3,3,3,3,3,5,3,3,3,3,12,5,5,849,5,5,6,5,12,11,6,5,13,8,3,3,3,3,3,3,12,3,3,5,5,12,5,5,3904,12,5,0,0,0,0,0,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 576 [1,1,7,5,0,0,0,0,0,1,1,1,10,7,0,0,0,0,0,1,1,1,3,3,0,0,0,0,0,1,1,1,53,1856,0,0,0,0,0,1,1,1,2112,3,0,0,0,0,0,2368,373,5,25,7,0,0,0,0,0,2624,2880,5,7,3136] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 640 [0,0,0,0,0,3,3,11,9,19,0,0,0,0,0,3392,13,3648,4160,4416,0,0,0,0,0,1,1,1,5,10,1,1,5,5,7,1,1,16,5,5,1,1,5,4672,9,1,1,68,9,5,1,1,30,4928,3,1,1,5,5,5,1,1,14,6] (by decide +kernel))
  exact sound 704 [6,1,1,5,5,5,1,1,9,5184,11,1,1,4,8,12,3,10,3,8,3,3,10,3,26,3,6,10,3,10,3,4,3,31,13,3,5,3,9,3,5,11,3,7,3,8,7,7,7,3,7,3,8,5440,5696,7,0,0,0,0,0,2,2,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from768 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 768 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 768 [2,2,0,0,0,0,0,2,2,3,2,3,0,0,0,0,0,2,2,6,2,6,0,0,0,0,0,2,9,6,9,6,0,0,0,0,0,3,3,11,2,2,0,0,0,0,0,2,2,3,2,2,0,0,0,0,0,2,2,6,2,4,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 832 [0,0,0,2,16,6,2,6,0,0,0,0,0,2,3,4,3,4,0,0,0,0,0,3,3,38,2,2,2,2,2,2,2,2,2,2,2,3,2,2,2,2,3,2,2,2,2,22,2,4,2,2,8,2,1635,2,7,6,2,8,2,6,6,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 896 [3,2,3,13,3,5,3,3,5,3,4,2,2,2,2,2,2,2,3,2,2,2,2,3,2,2,2,2,22,2,4,2,2,8,2,1601,2,7,6,2,8,2,6,6,2,3,2,3,13,3,5,3,3,5,0,0,0,0,0,2,2,2,2,2] (by decide +kernel))
  exact sound 960 [0,0,0,0,0,2,2,5952,2,19,0,0,0,0,0,2,2,6,2,5,0,0,0,0,0,5,3,6208,3,5,0,0,0,0,0,3,3,8,2,2,0,0,0,0,0,2,2,5,2,2,0,0,0,0,0,2,2,5,2,6464,0,0,0,0] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from1024 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1024 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1024 [0,2,3,3,2,3,0,0,0,0,0,6720,3,6976,3,7232,0,0,0,0,0,3,3,14,2,2,2,2,2,2,2,2,2,2,2,7,2,2,2,2,18,2,2,2,2,5,2,9,2,2,15,2,3,2,3,3,7,3,12,3,7,3,3,13] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1088 [3,7488,3,9,3,3,8,3,10,2,2,2,2,2,2,2,7,2,2,2,2,18,2,2,2,2,5,2,9,2,2,15,2,3,2,3,3,7,3,12,3,7,3,3,13,3,7522,3,9,3,3,8,0,0,0,0,0,2,2,2,2,2,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1152 [0,0,0,2,2,9,2,4,0,0,0,0,0,3,4,8,8,10,0,0,0,0,0,10,4,4,4,4,0,0,0,0,0,5,4,1346,2,2,0,0,0,0,0,2,2,4,2,2,0,0,0,0,0,2,2,6,2,10,0,0,0,0,0,4] (by decide +kernel))
  exact sound 1216 [4,4,4,6,0,0,0,0,0,12,5,5,17,8,0,0,0,0,0,4,4,20,2,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,11,2,2,2,2,11,4,4,4,4,11,833,4,4,4,4,3939,5,11,4,4,11,9,10,5,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from1280 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1280 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1280 [11,4,5,12,9,7,4,2,2,2,2,2,2,2,4,2,2,2,2,11,2,2,2,2,11,4,4,4,4,11,867,4,4,4,4,3905,5,11,4,4,11,9,10,5,5,11,4,5,12,9,0,0,0,0,0,2,2,2,2,2,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1344 [0,16,6,4,4,4,0,0,0,0,0,7,6,15,15,9,0,0,0,0,0,6,9,4,6,4,0,0,0,0,0,4,4,8,2,2,0,0,0,0,0,2,2,6,2,2,0,0,0,0,0,7,11,7,9,4,0,0,0,0,0,7744,52,18] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1408 [1857,8000,0,0,0,0,0,6,9,8256,4,4,0,0,0,0,0,20,2113,24,2,2,2,2,2,2,2,2,2,2,2,10,2369,8,357,18,4,20,24,9024,6,10,8512,8768,28,612,10,3427,37,12,6,3683,2625,4195,2881,4451,4,6,6,6,3137,6,28,18] (by decide +kernel))
  exact sound 1472 [9536,12,14,9792,13,2,2,2,2,2,2,2,10,2403,8,323,18,4,20,24,9058,6,10,8546,8802,28,578,10,3393,37,12,6,3649,2659,4161,2915,4417,4,6,6,6,3171,6,28,18,9570,12,14,0,0,0,0,0,4,4,4,9,6,0,0,0,0,0,15] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from1536 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1536 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1536 [4,4,5,4,0,0,0,0,0,4,4,4673,38,8,0,0,0,0,0,69,9280,8,9,4,0,0,0,0,0,29,10,4929,2,2,0,0,0,0,0,4,5,4,4,4,0,0,0,0,0,13,10048,5,4,5,0,0,0,0,0,4,8,4,6,4] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1600 [0,0,0,0,0,8,4,5185,4,10,0,0,0,0,0,3,4,7,9,11,2,2,4,9,7,2,2,7,1382,2,2,2,5,9,2,2,4,25,10304,2,2,5,3,9,2,2,9,9,2,2,2,3,11,2,2,30,7607,12,2,2,4,4,6,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1664 [2,8,10,2,2,4,7,10,2,2,4,6,6,2,2,7,6,6,2,6,6789,6,2,2,8,6,6,2,7,7,6,5441,2,5697,6,6,1123,7,9,3,8,2,7,3,4,1089,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] (by decide +kernel))
  exact sound 1728 [1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,2,2,1,1,1,3,5,1,1,1,3,5,1,1,1,3,5,1,1,3,5,3,1,1,15,5,5,1,1,16,5,10560,1,1,8,5,5,1,8,11,5,9,1,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from1792 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1792 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1792 [2,2,3,1,2,2,3,13,2,2,2,3,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,2,2,1,1,1,3,5,1,1,1,3,5,1,1,1,3,5,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1856 [1,3,5,3,1,1,15,5,5,1,1,16,5,10577,1,1,8,5,5,1,8,11,5,9,1,2,2,2,3,1,2,2,3,13,2,2,2,3,8,2,2,3,3,6,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1920 [1,1,1,1,2,1,1,1,1,2,1,1,1,1,3,1,1,1,3,21,1,1,1,3,7,1,1,1,3,7,1,1,1,1619,10816,1,1,6,5,5,1,1,9,7,7,1,1,5,5,5,1,1,2,2,10,1,2,2,2,12,7,2,2,4] (by decide +kernel))
  exact sound 1984 [14,2,2,2,32,4,2,2,2,3,37,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,0,1,1,1,2,1,1,1,1,2,1,1,1,1,3,1,1,1,3,21,1,1,1,3,7,1,1,1,3,7,1,1,1,1602,10833,1,1,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from2048 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2048 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2048 [5,5,1,1,9,7,7,1,1,5,5,5,1,1,2,2,10,1,2,2,2,12,7,2,2,4,14,2,2,2,32,4,2,2,2,9,5746,2,2,4,5490,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2112 [1,1,4,1,1,1,1,11072,1,1,1,1,5953,1,1,1,18,9,1,1,1,4,4,1,1,1,6482,7,1,1,1,22,5,1,1,4,4,11328,1,1,2,2,2,1,1,2,2,12,4,2,2,2,6209,7,2,2,4,11840,6738,2,2,11584,6994,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2176 [2,2,7250,17,2,2,2,12096,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,4,1,1,1,1,11089,1,1,1,1,5970,1,1,1,18,9,1,1,1,4,4,1,1,1,6465,7,1,1,1,22,5,1,1,4,4,11345] (by decide +kernel))
  exact sound 2240 [1,1,2,2,2,1,1,2,2,12,4,2,2,2,6226,7,2,2,4,11857,6721,2,2,11601,6977,2,2,2,7233,17,2,2,2,8,4,2,2,4,4,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from2304 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2304 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2304 [12352,1,1,1,1,17,1,1,1,1,19,1,1,1,4,4,1,1,1,8,8836,1,1,1,29,14,1,1,1,2,2,1,1,2,2,2,12608,6,2,2,7,11,2,2,2,6,6,2,2,2,6,12,2,2,10,7489,15,2,2,8,6,2,2,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2368 [9,7,2,2,2,9,13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,12369,1,1,1,1,17,1,1,1,1,19,1,1,1,4,4,1,1,1,8,8836,1,1,1,29,14,1,1,1,2,2,1,1,2,2,2,12625,6] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2432 [2,2,7,11,2,2,2,6,6,2,2,2,6,12,2,2,10,7506,15,2,2,8,6,2,2,2,9,7,2,2,2,14,10,2,2,6,10,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1] (by decide +kernel))
  exact sound 2496 [1,1,1,3,1,1,1,1,8,1,1,1,3,4,1,1,1,4,5,1,1,1,9,11,2,14,3,3,7,3,7,3,9,3,3,23,3,9,3,12864,3,3,5,3,9,3,3,20,3,13120,3,7,3,12,11,3,4,3,4,3,16,7,7,7] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from2560 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2560 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2560 [4,5,3,3,1347,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1,8,1,1,1,3,4,1,1,1,4,5,1,1,1,9,11,2,14,3,3,7,3,7,3,9,3,3,23,3,9] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2624 [3,12881,3,3,5,3,9,3,3,20,3,13137,3,7,3,12,11,3,4,3,4,3,16,7,7,7,4,9,13888,3,13,5,11,3,5,11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,4,1,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2688 [1,10,1,1,1,1,10,1,1,1,4,10,6,3,11,3,6,3,23,3,3,10,3,834,3,3,8,3,13376,3,6,3,3,3923,3,4,3,10,3,3,29,3,4,10,8,8,12,9,8,4,28,4,8,10,13632,3,14144,4,14400,11,3,8,3,6] (by decide +kernel))
  exact sound 2752 [3,3,19,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,4,1,1,1,1,10,1,1,1,1,10,1,1,1,4,10,6,3,11,3,6,3,23,3,3,10,3,851,3,3,8,3,13393,3,6,3,3,3906,3,4,3,10] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from2816 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2816 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2816 [3,3,29,3,4,10,8,8,12,9,8,4,28,4,8,10,13649,3,14161,4,14417,11,3,8,3,3,13427,3,11124,3,885,3,16,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1,1,1,1,5,1,1,1,1,11] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2880 [15,3,5,3,3,5,3,13,3,13,6,3,10,3,6,3,8,3,3,14656,6,5,5,12149,14,14912,14,46,8,5,7762,5,51,10,17,6,1875,6,8018,26,5,5,8,15168,3,10,5,24,3,5,5,3,8,3,8274,3,3,10,3,10,3,6,3,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2944 [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1,1,1,1,5,1,1,1,1,11,15,3,5,3,3,5,3,13,3,13,6,3,10,3,6,3,8,3,3,14673,6,5,5,12149,14,14929,14,46,8,5,7745,5,51,10,17,6,1858,6] (by decide +kernel))
  exact sound 3008 [8001,26,5,5,8,15185,3,10,5,24,3,5,5,3,8,3,8257,3,3,10,3,10,5,14963,14,5,5,6,5,5,5,12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,9,2370,3,7,3,341,3,17,3,3,5,19] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from3072 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3072 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 3072 [3189,23,15424,9025,15936,5,7,9,15680,8513,11,8769,13,27,16448,596,11125,9,16192,3411,5,36,16,11,5,5,7,3667,16704,2626,16960,4179,3,2882,17216,4435,17,3,9,5,15987,5,5,5,19,3138,14,5,19,27,16499,17,17472,9537,8564,11,22,13,19,9793,2114,12,23,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 3136 [1,1,1,1,1,1,1,1,1,1,1,1,1,9,9,2387,3,7,3,324,3,17,3,3,5,19,3189,23,15441,9042,15953,5,7,9,15697,8530,11,8786,13,27,16465,579,11125,9,16209,3394,5,36,16,11,5,5,7,3650,16721,2643,16977,4162,3,2899,17233,4418,17,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 3200 [9,5,15987,5,5,5,19,3155,14,5,19,27,16499,17,17489,9554,8564,11,22,13,18240,11,5,12404,16,16243,3445,30,18496,9,1,1,1,1,1,1,1,1,1,1,3,4,3,1621,3,3,8,10852,5,3,3,6,4,3,3,5,3,4,3,3,14,4,3,3] (by decide +kernel))
  exact sound 3264 [3,15,4,3,3,14,12,3,10066,3,4,4,3,3,4,12,3,3,3,5,4674,3,37,7,7,3,3,8,7,5,3,3,5,11,3,3,70,7,9281,17728,7,17984,8,3,3,104,7,25,3,8,5203,6263,3,10,9,7,28,12,9,5,4930,1,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert5from3328 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 5 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3328 92 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 28) (sound 3328 [1,1,3,4,3,1621,3,3,8,10852,5,3,3,6,4,3,3,5,3,4,3,3,14,4,3,3,3,15,4,3,3,14,12,3,10049,3,4,4,3,3,4,12,3,3,3,5,4691,3,37,7,7,3,3,8,7,5,3,3,5,11,3,3,87,7] (by decide +kernel))
  exact sound 3392 [9298,17745,7,18001,8,3,3,104,7,25,3,8,5186,6263,3,10,9,7,12,21,4,4,5,3,4,15,9,18752] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from0 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 0 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 0 [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,3,9,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,20,16019,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,7,3,7,0,0,0,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 64 [0,0,0,1,1,1,1,1,1619,10833,8,7,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,10,4,0,0,0,0,0,0,0,0,0,0,2,2,4,4,2,2,2,9,5746,0,0,0,0,0,0,0,0,0,0,2,2,4,4] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 128 [2,2,2,10,8,0,0,0,0,0,0,0,0,0,0,14,15,4,4,4,10561,24,10,10,0,0,0,0,0,0,0,0,0,0,7,7,10,4,4,4,8,12931,19008,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,12,4,1,1] (by decide +kernel))
  exact sound 192 [1,1,1,2,2,4,4,1,1,1,1,1,2,2,2,7,5,1,1,1,1,1,2,2,4,4,1,1,1,1,1,2,2,2,9,5,1,1,1,1,1,2,2,11,4,1,1,1,1,1,4,4,4,9,7,1,1,1,1,1,5970,5,9,13] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from256 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 256 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 256 [1,1,1,1,1,4,4,4,13443,11140,1,1,1,1,1,22,5,19520,18,1,1,1,1,1,2,2,2,6,6,2,2,4,4,2,2,2,6226,4,2,2,2,6,6738,2,2,11601,6994,6,2,2,8,4,2,2,2,8,4,2,2,2,7,12,2,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 320 [20032,6,6,2,2,16,6,2,2,2,6,4,4,4,4,6,16,8324,4,4,4,13,6,6,12165,17,20288,20544,6,11,59,14740,7,6,15201,16,6,4,4,4,7,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,8,8,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 384 [0,0,0,0,0,0,1,1,1,1,1,2,2,8,36,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,6,3205,15457,19264,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,19,10,16003,6,0,0,0,0,0,0,0,0,0,0,1] (by decide +kernel))
  exact sound 448 [1,1,1,1,2,2,6,11,0,0,0,0,0,0,0,0,0,0,2,2,20,6,2,2,2,6,19776,0,0,0,0,0,0,0,0,0,0,2,2,6,6,2,2,2,14,10,0,0,0,0,0,0,0,0,0,0,5,1603,4,10817,4,7,4,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from512 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 512 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 512 [5,0,0,0,0,0,0,0,0,0,0,8,4,6,4,6,4,9,6,4,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,9,11,3,14,1,1,1,1,1,3,26,3,6,1,1,1,1,1,3,31,13,3,12,1,1,1,1,1,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 576 [7,3,8,1,1,1,1,1,3,8,5474,5730,7,1,1,1,1,1,18,6,3,8,1,1,1,1,1,3,6,3,3,10,1,1,1,1,1,3,5,3,9,1,1,1,1,1,3,9,3,7,7,1,1,1,1,1,8,5,8,4,1,1,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 640 [1,4,5,3,3,7,3,13,2,14,3,3,7,3,20800,3,19060,10562,3,23,3,9,3,9,19,3,5,3,9,3,3,20,3,7,3,7,7,15,11,3,4,3,4,14,18,6,6,6,4,9,13905,3,13,3,21056,3,3,7,3,12915,3,19009,10613,3] (by decide +kernel))
  exact sound 704 [5,3,9,3,3,13171,3,5,3,12,3,3,20,3,13,3,7,7,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,7,3,52,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,8,6,8,4,0,0,0,0,0,0,0,0] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from768 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 768 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 768 [0,0,1,1,1,1,1,3,12097,3,6,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,8,3,4,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,10,13940,3,23,0,0,0,0,0,0,0,0,0,0,3,11073,3,851,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 832 [3,8,3,6,0,0,0,0,0,0,0,0,0,0,17,5954,8,4,10,8,8,12,12,0,0,0,0,0,0,0,0,0,0,3,6466,3,6,3,3,13427,3,11124,0,0,0,0,0,0,0,0,0,0,3,21,3,4,11329,19521,9,17,6005,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 896 [0,0,0,0,0,0,0,1,1,1,1,1,11,5,3,5,1,1,1,1,1,3,14,3,6,1,1,1,1,1,3,6210,11841,3,27,1,1,1,1,1,26,5,7,6722,1,1,1,1,1,11585,7234,6978,16,5,1,1,1,1,1,7,5,3,5,1] (by decide +kernel))
  exact sound 960 [1,1,1,1,3,7,3,3,5,1,1,1,1,1,3,6,3,11,1,1,1,1,1,20033,5,5,7,5,1,1,1,1,1,15,6,5,5,1,1,1,1,1,5,5,3,3,13,3,15,3,5,3,3,5,3,15,3,8308,6,3,10,3,6,3] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from1024 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1024 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1024 [14,12,5,5,6,5,5,12149,14,16,5,20289,5,20545,7762,5,51,10,17,58,18,14724,5,6,5,5,8,15185,3,15,3,5,3,3,5,3,8,3,8274,6,3,6,3,6,5,14963,14,5,5,5,5,5,12149,14,12,6,20340,5,20596,0,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1088 [0,0,0,0,0,1,1,1,1,1,5,5,7,5,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,7,5,7,21312,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,3,17,3,21568,0,0,0,0,0,0,0,0,0,0,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1152 [1,1,1,7,8,35,12,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,13684,10,3,17,0,0,0,0,0,0,0,0,0,0,5,5,19,3189,23,15441,19,19265,1401,0,0,0,0,0,0,0,0,0,0,12353,16,16209,3411,5,36,16,13,21824] (by decide +kernel))
  exact sound 1216 [0,0,0,0,0,0,0,0,0,0,3,18,3,9,5,15987,5,5,5,0,0,0,0,0,0,0,0,0,0,7,28,8820,13,18257,11,5,12404,16,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,5,4,10,6,1,1,1,1,1,5,12609] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from1280 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1280 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1280 [10,5,1,1,1,1,1,6,5,5,8,22080,1,1,1,1,1,19,11,5,11,1,1,1,1,1,9,5,7490,19777,9,1,1,1,1,1,15,22336,3,14,1,1,1,1,1,7,8,5,6,22848,1,1,1,1,1,5,22592,5,5,1,1,1,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1344 [5,13,9,9,5,1,1,1,1,1,23104,11,23360,21,1,1,1,1,1,4,20,23616,5,12,3,4,3,1604,3,3,8,10818,5,3,3,6,4,3,3,5,3,4,4,3,14,4,3,3,3,15,4,3,3,4,12,3,10066,3,4,4,3,23872,7,7] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1408 [3,3,3,5,4691,3,37,5,11,3,3,8,7,5,3,3,5,8,3,3,87,7,9298,17745,7,18018,6263,3,10,9,7,25,3,8,5203,7,0,0,0,0,0,0,0,0,0,0,2,2,4,25,10321,2,2,5,9,0,0,0,0,0,0,0,0,0] (by decide +kernel))
  exact sound 1472 [0,2,2,30,7607,12,2,2,3,11,0,0,0,0,0,0,0,0,0,0,2,2,4,6,6,2,2,7,10,0,0,0,0,0,0,0,0,0,0,2,7,7,6,5458,2,5714,6,6,0,0,0,0,0,0,0,0,0,0,3,17,4,5,2,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from1536 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1536 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1536 [2,7,1348,0,0,0,0,0,0,0,0,0,0,2,2,5,3,2,2,2,9,9,0,0,0,0,0,0,0,0,0,0,2,2,4,4,2,2,2,8,10,0,0,0,0,0,0,0,0,0,0,2,2,8,6,2,2,6,6789,6,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1600 [0,0,0,0,0,0,2,7,3,4,2,7,9,3,8,0,0,0,0,0,0,0,0,0,0,3,8,4,10,2,2,2,13,6,2,2,4,12,10,1,2,13,6,2,2,2,8,6,2,2,21091,20801,24640,2,2,19044,3,10563,2,2,12865,22,2,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1664 [2,8,4,2,2,8,4,18,2,2,4,4,24896,2,2,8,13121,2,2,2,6,19,2,2,11,6,25408,2,2,6,15,6,2,14,12,10,2,2,15,3,6,2,6,3,6,13,3,17,3,5,23938,5,5,5,6,3,4,8,10,13889,2,2,4,12] (by decide +kernel))
  exact sound 1728 [10,2,2,21057,20835,2,2,2,8,6,1,2,2,12899,22,2,2,19010,3,10597,2,2,8,4,2,2,2,8,4,2,2,2,8,13155,2,2,4,4,24930,2,2,11,6,2,2,2,6,19,2,2,14,12,10,2,2,6,15,6,2,6,3,6,2,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from1792 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 1792 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 1792 [15,3,6,5,5,5,5,6,3,17,3,5,23938,0,0,0,0,0,0,0,0,0,0,2,2,24128,24384,6,2,2,6,6,0,0,0,0,0,0,0,0,0,0,2,2,11,6,6,2,2,51,46,0,0,0,0,0,0,0,0,0,0,2,2,5] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 1856 [5,25152,2,2,6,15,0,0,0,0,0,0,0,0,0,0,5,7,3,5,26,7,7,3,5,0,0,0,0,0,0,0,0,0,0,3,9,5,5,2,2,2,8,8,0,0,0,0,0,0,0,0,0,0,2,2,5,12098,2,2,2,5,18,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 1920 [0,0,0,0,0,0,0,0,0,2,2,8,5,2,2,2,5,15559,0,0,0,0,0,0,0,0,0,0,2,2,3,7,2,2,9,3,17,0,0,0,0,0,0,0,0,0,0,3,9,3,11,16343,15,25664,25920,31,0,0,0,0,0,0,0,0] (by decide +kernel))
  exact sound 1984 [0,0,3,9,9,13924,2,2,2,22,10,2,2,14179,7,5,2,2,22,10,2,2,2,5,9,2,2,5,6501,7,2,2,15,11074,7,2,2,835,13377,2,2,2,5,7,2,2,5,5,26688,2,2,26176,17,26432,2,2,9,3907,2,2,2,3,28,2] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from2048 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2048 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2048 [2,3,20,23,7,16,3,5955,7,7,19556,3,8,9,7,7,3,7,27,11,3,11,27968,3,26944,3,19,7,27200,27456,16,7,3,9,14401,13633,10,2,2,14145,7,5,2,2,5,6467,2,2,2,5,9,2,2,2,869,13411,2,2,15,11108,7,2,2,5] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2112 [5,2,2,2,5,7,2,2,2,9,3941,2,2,26210,17,26466,2,2,3,20,2,2,2,3,28,11330,7,19522,3,8,7,16,3,5989,7,27,11,3,11,9,7,7,3,7,5,27234,27490,16,7,3,26978,3,19,7,0,0,0,0,0,0,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2176 [2,2,4,13,6,2,2,5,4,0,0,0,0,0,0,0,0,0,0,2,2,6211,4,11842,2,2,14,26,0,0,0,0,0,0,0,0,0,0,4,25,4,4,5,6,8,6723,5,0,0,0,0,0,0,0,0,0,0,11586,4,7235,4,6979,10,15] (by decide +kernel))
  exact sound 2240 [27712,4,0,0,0,0,0,0,0,0,0,0,21,6,4,4,2,2,2,4,5,0,0,0,0,0,0,0,0,0,0,2,2,6,28224,2,2,2,12,4,0,0,0,0,0,0,0,0,0,0,2,2,5,5,2,2,2,10,6,0,0,0,0,0] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from2304 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2304 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2304 [0,0,0,0,0,20034,5,4,6,4,28480,6,28736,4,0,0,0,0,0,0,0,0,0,0,8,14,28992,5,10,4,8,4,5,0,0,0,0,0,0,0,0,0,0,4,10,4,4,2,2,2,4,12,2,2,4,14,4,2,2,4,12,2,2,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2368 [12,4,2,2,4,14,11911,2,2,8292,9,5,2,2,7,9,2,2,2,5,14657,2,2,13,5,11,4,4,4,4,11,5,14913,4,13,4,45,12133,7,13,4,15,4,4,28,20290,25819,4,5,20546,11,7746,5,4,1859,50,5,9,8002,16,25,57,32,17] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2432 [31040,14708,63,4,9,5,11,4,9,4,4,7,23,15169,2,2,4,14,4,2,2,4,14,2,2,2,12,4,2,2,2,7,9,2,2,8258,9,5,2,2,13,5,2,2,2,5,14691,4,5,14947,4,13,4,4,4,4,11,4,15,4,4,4,45,12133] (by decide +kernel))
  exact sound 2496 [7,13,4,11,7780,5,4,20324,25819,4,5,20580,16,25,57,32,1893,50,5,9,8036,9,5,11,4,9,31074,14708,63,4,9,0,0,0,0,0,0,0,0,0,0,2,2,12,29248,6,2,2,29504,14,0,0,0,0,0,0,0,0,0,0,29760,4,4,4] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from2560 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2560 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2560 [30016,6,30272,4,4,0,0,0,0,0,0,0,0,0,0,11,9,30528,30784,6,6,15,6,11,0,0,0,0,0,0,0,0,0,0,11,6,31296,4,6,6,1142,21313,4,0,0,0,0,0,0,0,0,0,0,4,14,4,31552,2,2,2,31808,10,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2624 [0,0,0,0,0,0,0,0,2,2,6,16,2,2,2,21569,6,0,0,0,0,0,0,0,0,0,0,4,4,4,4,7,7,32064,4,32320,0,0,0,0,0,0,0,0,0,0,18,6,9794,7,2115,34,11,11,22,0,0,0,0,0,0,0,0,0] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2688 [0,6,4,7,4,4,4,19,4,9,0,0,0,0,0,0,0,0,0,0,8,13668,13925,9,2,2,2,16,6,2,2,8,325,2371,2,2,16,6,2,2,2,8,4,2,2,11,17,10,13,4,4,4,9026,18,15937,3173,4,22,6,15425,8,18,33344,19266] (by decide +kernel))
  exact sound 2752 [6,1385,10,16,21,17507,12,15681,26,8514,16449,10,580,8770,11109,12,8,21093,6,6,27,20837,29,12354,18531,15,8,16193,10,3395,4,4,4,35,6,15,3651,12,22,21825,6,8,25,33856,34112,10,34368,16705,2883,2627,17217,16961,4419,4163,16,2,2,8,359,2405,2,2,11,17] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from2816 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 2816 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 2816 [2,2,2,8,4,4,18,15971,3139,4,13,4,4,4,9060,33378,19300,6,1385,22,6,15459,8,18,9538,26,8548,16483,10,16,21,17473,12,15715,21093,6,6,27,614,8804,11109,12,8,18241,16227,10,3429,4,29,12388,18497,15,8,3685,12,22,21859,4,4,35,6,15,36416,34402] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 2880 [16739,2917,2661,8,25,33890,34146,10,0,0,0,0,0,0,0,0,0,0,4,4,32576,12610,4,9,9,4,32832,0,0,0,0,0,0,0,0,0,0,5,33088,4,20,4,33600,7,4,22081,0,0,0,0,0,0,0,0,0,0,6,18,12,10,6,4,17,10] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 2944 [21,0,0,0,0,0,0,0,0,0,0,8,8,4,4,7491,34624,19778,8,8,0,0,0,0,0,0,0,0,0,0,34880,14,11,22337,2,2,2,13,8,0,0,0,0,0,0,0,0,0,0,6,4,7,35136,4,7,5,4,22849,0,0,0,0,0,0] (by decide +kernel))
  exact sound 3008 [0,0,0,0,35392,4,4,22593,35648,4,35904,4,9,0,0,0,0,0,0,0,0,0,0,4,27,12,4,8,8,8,36160,4,0,0,0,0,0,0,0,0,0,0,27,23105,11,10,8,23361,4,20,4931,0,0,0,0,0,0,0,0,0,0,3,4,19] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from3072 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3072 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 3072 [3,23617,9,4,5,11,2,2,2,3,7,2,10836,1605,4,2,2,2,3,7,2,10819,1622,4,3,2,2,2,4,5,2,3,3,2,2,2,2,4,5,2,3,3,2,3,2,2,2,13,14,3,3,2,2,2,2,2,13,14,3,3,2,2,5,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 3136 [2,3,3,11,3,2,2,10050,2,2,3,3,11,3,2,2,10067,23873,2,6,4,6,4692,2,2,2,36,2,6,4,6,4675,2,2,2,36,4,4,6,10,4,2,2,2,2,7,4,6,10,4,2,2,2,2,7,4,6,7,9299,2,17746,2,6,71] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 3200 [17985,6,7,9282,2,17729,2,6,88,18002,6,6247,24,2,2,9,7,8,5204,6,6247,24,2,2,9,7,8,5187,6,6,11,2,20,3,3,14,3,8,4,11,2,20,3,3,14,3,8,4,18753,1,1,1,1,1,3,6,8,1366,6,1,1,1,1,3] (by decide +kernel))
  exact sound 3264 [6,8,1366,6,1,1,1,1,1,3,4,24,8,10305,1,1,1,1,3,4,24,8,10322,1,1,1,1,1,4,8,2,8,8,1,1,1,1,4,8,2,8,8,1,1,1,1,1,29,2,7591,10,11,1,1,1,1,29,2,7591,10,11,1,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from3328 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3328 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 3328 [1,1,3,7,3,9,5,1,1,1,1,3,7,3,9,5,1,1,1,1,1,3,6,5,9,5,1,1,1,1,3,6,5,9,5,1,1,1,1,5,7,6773,5,5,5,1,1,1,5,7,6773,5,5,5,1,1,1,6,5715,6,5,5,5,5442] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 3392 [1,1,6,5698,6,5,5,5,5459,1,1,6,6,8,2,2,3,7,1107,1,6,6,8,2,2,3,7,1090,2,2,3,16,6,3,8,4,10,1,1,1,1,1,3,6,8,1349,6,1,1,1,1,1,3,4,24,8,1,1,1,1,1,3,4,24] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 3456 [8,10322,1,1,1,1,1,4,8,2,8,1,1,1,1,1,4,8,2,8,8,1,1,1,1,1,29,2,7591,10,1,1,1,1,1,29,2,7591,10,11,1,1,1,1,1,3,7,3,9,1,1,1,1,1,3,7,3,9,5,1,1,1,1,1] (by decide +kernel))
  exact sound 3520 [3,6,5,9,1,1,1,1,1,3,6,5,9,5,1,1,1,1,5,7,6773,5,5,1,1,1,1,5,7,6773,5,5,5,1,1,1,6,5715,6,5,5,5,1,1,1,6,5715,6,5,5,5,5459,1,1,6,6,8,2,2,3,7,1,1,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from3584 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3584 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 3584 [6,8,2,2,3,7,1107,2,2,3,24,5,3,36672,3,8,2,2,3,24,5,3,36689,3,8,36928,0,1,1,1,1,3,12,11,5,9,1,0,1,1,3,12,11,5,9,1,1,1,1,1,21075,7,20819,5,24658,1,1,1,1,21075,7,20802,5,24641] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 3648 [1,1,1,1,1,19028,12883,2,21,10564,1,1,1,1,19028,12866,2,21,10581,1,1,1,1,1,7,7,3,3,17,1,1,1,1,7,7,3,3,17,1,1,1,1,1,3,7,3,13139,24897,1,1,1,1,3,7,3,13122,24914,1,1,1,1,1,10,5] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 3712 [5,18,25426,1,1,1,1,10,5,5,18,25409,1,1,1,1,13,5,11,14,9,5,1,1,1,13,5,11,14,9,5,1,1,1,5,14,2,2,5,5,12,1,1,5,14,2,2,5,5,12,4,2,4,16,4,2,4,4,5,23922,2,4,16,4] (by decide +kernel))
  exact sound 3776 [2,4,4,5,23922,2,2,3,7,7,3,9,9,13890,1,1,1,1,1,3,12,11,5,9,1,1,1,1,1,21058,7,20819,5,1,1,1,1,1,21075,7,20819,5,24658,0,1,1,1,1,19028,12883,2,21,1,1,0,1,1,19011,12883,2,21,10581,1,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from3840 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 3840 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 3840 [1,1,1,7,7,3,3,1,1,1,1,1,7,7,3,3,17,1,1,1,1,1,3,7,3,13139,1,1,1,1,1,3,7,3,13139,24914,1,1,1,1,1,10,5,5,18,1,1,1,1,1,10,5,5,18,25426,1,1,1,1,13,5,11,14,9] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 3904 [1,1,1,1,13,5,11,14,9,5,1,1,1,5,14,2,2,5,5,1,1,1,5,14,2,2,5,5,12,4,2,4,16,4,2,4,4,5,4,2,4,16,4,2,4,4,5,23922,2,2,8,17778,18034,4,37696,26,9,2,2,8,17778,18034,4,37713] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 3968 [26,9,8,1,1,1,1,1,4,7,37184,7,4,1,1,1,1,4,7,37201,7,4,1,1,1,1,1,24129,5,24385,5,5,1,1,1,1,24146,5,24402,5,5,1,1,1,1,1,4,4,12116,17,37440,1,1,1,1,4,4,12116,17,37457,1,1,1,1] (by decide +kernel))
  exact sound 4032 [1,10,50,5,45,5,1,1,1,1,10,50,5,45,5,1,1,1,1,1,7,4,4,15543,7,1,1,1,1,7,4,4,15543,7,1,1,1,1,1,4,5,4,14,25153,1,1,1,1,4,5,4,14,25170,1,1,1,1,8,2,2,6,16,1108,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from4096 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 4096 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 4096 [1,1,8,2,2,6,16,1108,4,4,6,6,6,2,2,4,4,25,4,6,6,6,2,2,4,4,25,16327,2,14,8,25682,2,25938,10,30,10,2,14,8,25682,2,25938,10,30,10,2,2,5,8,32404,4,10,4,4,1,1,1,1,1,4,7,37201,7] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 4160 [4,1,1,1,1,1,24146,5,24402,5,1,1,1,1,1,24146,5,24402,5,5,1,1,1,1,1,4,4,12099,17,1,1,1,1,1,4,4,12116,17,37457,1,1,1,1,1,10,50,5,45,1,1,1,1,1,10,50,5,45,5,1,1,1,1,1,7] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 4224 [4,4,15543,1,1,1,1,1,7,4,4,15543,7,1,1,1,1,1,4,5,4,14,1,1,1,1,1,4,5,4,14,25170,1,1,1,1,8,2,2,6,16,1,1,1,1,8,2,2,6,16,1108,4,4,6,6,6,2,2,4,4,4,4,6,6] (by decide +kernel))
  exact sound 4288 [6,2,2,4,4,25,16327,2,14,8,25682,2,25938,10,30,16327,2,14,8,25665,2,25921,10,30,10,2,2,4,11,22693,4,4,10,4,2,2,4,11,22693,4,4,10,4,37952,1,1,1,1,1,14163,21,6,9,4,1,1,1,1,14163,21,6,9,4,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from4352 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 4352 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 4352 [1,1,1,1,4,4,6485,8,6,1,1,1,1,4,4,6485,8,6,1,1,1,1,1,14,853,11075,13395,6,1,1,1,1,14,836,11092,13378,6,1,1,1,1,1,4,4,4,6,26706,1,1,1,1,4,4,4,6,26689,1,1,1,1,1,26177,8,16] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 4416 [3925,26433,1,1,1,1,26194,8,16,3908,26450,1,1,1,1,1,2,2,19,27,22,1,1,1,1,2,2,19,27,22,11348,6,6,15,19540,2,2,5956,7,6,6,6,15,19540,2,2,5973,7,6,8,26,6,10,6,2,2,10,6,27986,26,6,10,6,2] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 4480 [2,10,6,27969,4,2,27218,26945,27474,2,15,18,6,6,2,27201,26962,27457,2,15,18,6,6,2,2,8,8,14402,8,13634,13908,9,1,1,1,1,1,14146,21,6,9,4,1,1,1,1,1,4,4,6468,8,1,1,1,1,1,4,4,6485,8,6,1,1,1] (by decide +kernel))
  exact sound 4544 [1,1,14,853,11092,13395,1,1,1,1,1,14,853,11092,13395,6,1,1,1,1,1,4,4,4,6,1,1,1,1,1,4,4,4,6,26706,1,1,1,1,1,26194,8,16,3925,1,1,1,1,1,26194,8,16,3925,26450,1,1,1,1,1,2,2,19,27,1] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from4608 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 4608 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 4608 [1,1,1,1,2,2,19,27,22,11331,6,6,15,19523,2,2,5973,7,11348,6,6,15,19540,2,2,5973,7,6,8,26,6,10,6,2,2,10,6,8,26,6,10,6,2,2,10,6,27986,4,2,27218,26962,27474,2,15,18,6,4,2,27218,26962,27474,2,15,18] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 4672 [6,6,2,2,38208,38464,38720,6,14,17,10,2,2,38225,38481,38737,6,14,17,10,38976,1,1,1,1,1,3,3,6,4,3,1,1,1,1,3,3,6,4,3,1,1,1,1,1,3,4,12,3,5,1,1,1,1,3,4,12,3,5,1,1,1,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 4736 [5,11,28242,3,7,1,1,1,1,5,11,28242,3,7,1,1,1,1,1,6212,13,3,25,11843,1,1,1,1,6229,13,3,25,11860,1,1,1,1,1,4,9,4,5,11,1,1,1,1,4,9,4,5,11,2,3,5,24,7,3,6741,3,4,4,3,5] (by decide +kernel))
  exact sound 4800 [24,7,3,6724,3,4,4,3,20052,28498,4,5,3,28754,5,3,10,20052,28498,4,5,3,28754,5,3,10,5,11587,9,3,14,7236,27730,3,3,6980,11604,9,3,14,7253,27713,3,3,6997,9,7,3,13,7,29010,3,4,4,6,7,3,13,7,29010,3,4,4,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from4864 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 4864 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 4864 [4,20,23650,5,12,3,4,3,1655,1,1,1,1,1,3,3,6,4,3,1,1,1,1,1,3,4,12,3,1,1,1,1,1,3,4,12,3,5,1,1,1,1,1,5,11,28225,3,1,1,1,1,1,5,11,28242,3,7,1,1,1,1,1,6229,13] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 4928 [3,25,1,1,1,1,1,6229,13,3,25,11860,1,1,1,1,1,4,9,4,5,1,1,1,1,1,4,9,4,5,11,2,3,5,24,7,3,6741,3,4,2,3,5,24,7,3,6741,3,4,4,3,20035,28498,4,5,3,28754,5,3,3,20052,28481,4,5] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 4992 [3,28737,5,3,10,5,11604,9,3,14,7253,27730,3,3,5,11604,9,3,14,7253,27730,3,3,6997,9,7,3,13,7,28993,3,4,4,9,7,3,13,7,29010,3,4,4,6,6,9,4,5,11,3,3,3,39232,6,9,4,5,11,3,3,3,39249,11,1,1] (by decide +kernel))
  exact sound 5056 [1,1,1,3,3,13,11,3,1,1,1,1,3,3,13,11,3,1,1,1,1,1,3,11,13,3,11895,1,1,1,1,3,11,13,3,11895,1,1,1,1,1,8276,6,8,8,4,1,1,1,1,8276,6,8,8,4,1,1,1,1,1,12,4,4,14658] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from5120 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 5120 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 5120 [10,1,1,1,1,12,4,4,14675,10,3,3,4,3,14931,3,3,3,12,10,3,4,3,14914,3,3,3,12,10,3,3,44,14,12117,3,6,3,12,27,3,44,14,12117,3,6,3,12,27,3,20291,10,25803,7764,3,4,4,3,20547,20308,10,25803,7747,3,4] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 5184 [4,3,20564,1860,15,49,24,4,56,8,31,8003,16,15,49,24,4,56,8,31,8020,16,8,31041,4,14692,10,62,3,3,8,8,31058,4,14692,10,62,3,3,8,8,3,3,3,9,6,3,22,3,15170,1,1,1,1,1,3,3,13,11,3,1,1,1,1] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 5248 [1,3,11,13,3,1,1,1,1,1,3,11,13,3,11895,1,1,1,1,1,8276,6,8,8,1,1,1,1,1,8259,6,8,8,4,1,1,1,1,1,12,4,4,14675,1,1,1,1,1,12,4,4,14675,10,3,3,4,3,14931,3,3,3,12,3,3] (by decide +kernel))
  exact sound 5312 [4,3,14931,3,3,3,12,10,3,3,44,14,12117,3,6,3,12,3,3,44,14,12117,3,6,3,12,27,3,20308,10,25803,7764,3,4,4,3,3,20308,10,25803,7764,3,4,4,3,20564,1877,15,49,24,4,56,8,31,8020,1877,15,49,24,4,56,8,31,8020] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from5376 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 5376 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 5376 [16,8,31058,4,14692,10,62,3,3,8,8,31058,4,14692,10,62,3,3,8,8,6,3,3,40256,38,3,3,3,12,6,3,3,40273,38,3,3,3,12,26,1,1,1,1,1,39488,31826,5,9,39744,1,1,1,1,39505,31826,5,9,39761,1,1,1,1,1,11] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 5440 [29522,29249,13,5,1,1,1,1,11,29505,29266,13,5,1,1,1,1,1,5,21587,15,5,1109,1,1,1,1,5,21587,15,5,1109,3,29761,5,3,30290,3,3,3,3,30017,29778,5,3,30273,3,3,3,3,30034,6,3,6,3,32082,3,3,3,32338,40000,3,6,3] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 5504 [32082,3,3,3,32338,40017,5,10,5,8,14,30529,5,30785,10,5,10,5,8,14,30546,5,30802,10,5,2133,17,33,5,10,9812,10,6,21,14,17,33,5,10,9812,10,6,21,14,5,10,5,5,1126,31297,21331,3,3,5,10,5,5,1126,31314,21314,3,3,5,3] (by decide +kernel))
  exact sound 5568 [5,3,3,18,6,3,3,8,20,5,3,3,18,6,3,3,8,20,3,3,3,13,13,3,40512,31553,40768,1,1,1,1,1,39505,31809,5,9,39761,1,1,1,1,1,11,29522,29266,13,1,1,1,1,1,11,29522,29266,13,5,1,1,1,1,1,5,21587,15] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from5632 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 5632 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 5632 [5,1,1,1,1,1,5,21570,15,5,1109,3,29778,5,3,30290,3,3,3,3,3,29778,5,3,30290,3,3,3,3,30034,6,3,6,3,32082,3,3,3,32338,6,3,6,3,32065,3,3,3,32321,40017,5,10,5,8,14,30546,5,30802,10,5,10,5,8,14,30546] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 5696 [5,30802,10,5,2133,17,33,5,10,9795,10,6,21,2116,17,33,5,10,9812,10,6,21,14,5,10,5,5,1126,31314,21331,3,3,5,10,5,5,1126,31314,21331,3,3,5,3,5,3,3,18,6,3,3,8,3,5,3,3,18,6,3,3,8,20,8,41024,10] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 5760 [5,41280,24,41536,21,8,8,41041,10,5,41297,24,41553,21,8,12,1,1,1,1,1,7,15,326,5,2372,1,1,1,1,7,15,343,5,2389,1,1,1,1,1,10,7,16,3,9,1,1,1,1,10,7,16,3,9,3,12,17,3,15955,3,3157,3,3,9027] (by decide +kernel))
  exact sound 5824 [12,17,3,15938,3,3157,3,3,9044,21,33362,5,19284,15426,5,7,1369,17,9,33345,5,19267,15443,5,7,1369,17,9,9556,15,25,20,8532,17491,16467,11,9,15682,15,25,20,8515,17491,16450,11,9,15699,581,21077,8771,5,11093,5,11,26,7,20821,21077,8788,5,11093,5,11,26] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from5888 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 5888 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 5888 [7,20821,18259,28,16211,12355,9,18515,3413,14,3,7,28,16194,12372,9,18515,3396,14,3,7,3,3669,3,11,34,21,5,21843,14,5,3652,3,11,34,21,5,21826,14,5,36434,7,34386,24,16723,33857,2901,34113,2645,9,7,34369,24,16706,33874,2884,34130,2628,9,17218,7,16962,13652,4420] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 5952 [13909,4164,8,15,1,1,1,1,1,7,15,343,5,2389,1,1,1,1,1,10,7,16,3,1,1,1,1,1,10,7,16,3,9,3,12,17,3,15955,3,3140,3,3,3,12,17,3,15955,3,3157,3,3,9044,21,33362,5,19284,15443,5,7,1369,17,21,33362,5] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 6016 [19284,15443,5,7,1369,17,9,9539,15,25,20,8532,17491,16467,11,9,9556,15,25,20,8532,17474,16467,11,9,15699,598,21077,8788,5,11093,5,11,26,7,598,21077,8788,5,11093,5,11,26,7,20821,18242,28,16211,12372,9,18515,3413,14,3,18259,28,16211,12372,9,18498,3413,14,3,7] (by decide +kernel))
  exact sound 6080 [3,3669,3,11,34,21,5,21843,14,3,3669,3,11,34,21,5,21843,14,5,36417,7,34386,24,16723,33874,2901,34130,2645,36434,7,34386,24,16723,33874,2901,34130,2645,9,26195,19030,13,41792,42048,12885,42304,42560,22,26195,19030,13,41809,42065,12885,42321,42577,22,9,1,1,1,1,1,18,12] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from6144 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 6144 256 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 192) (sound 6144 [26,7,21,1,1,1,1,18,12,26,7,21,3,3,8,3,8,32577,3,12611,32850,3,3,8,3,8,32594,3,12628,32833,3,3,5,6,3,4,6,3,35154,22867,3,5,6,3,4,6,3,35154,22867,3,3,4,33618,33089,6,3,3,19,22099,3,4,33601,33106,6] (by decide +kernel))
  apply appendCover (p := 64) (q := 128) (sound 6208 [3,3,19,22082,3,35666,35410,3,3,35922,3,3,22611,8,35700,35410,3,3,35922,3,3,22611,8,35700,5,5,3,17,16,11,9,9,20,5,5,3,17,16,11,9,9,20,5,7,3,7,26,7,11,36178,3,3,7,3,7,26,7,11,36178,3,3,7,7543,7] (by decide +kernel))
  apply appendCover (p := 64) (q := 64) (sound 6272 [34642,7,19796,3,7,3,7,7492,7,34625,7,19779,3,7,3,7,7509,7,26,23379,23123,3,10,19,9,4949,7,26,23379,23123,3,10,19,9,4949,7,36,34881,32,13,10,10,5,22338,11,1,1,1,1,1,18,12,26,7,21,3,3,8,3,8,32594,3,12628,32850] (by decide +kernel))
  exact sound 6336 [3,3,8,3,8,32594,3,12628,32850,3,3,5,6,3,4,6,3,35137,22867,3,5,6,3,4,6,3,35154,22850,3,3,4,33618,33106,6,3,3,19,22099,3,4,33618,33106,6,3,3,19,22099,3,35666,35393,3,3,35922,3,3,22594,8,35649,35410,3,3,35905,3,3] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
include eqrevAcc eqfuel eqrev eqrun eqfirstValue eqseeds eqcheckCode eqcheckChunk in
private theorem cert6from6400 :
    ∀ P : ℕ → ℕ → Prop,
      (∀ start (codes : List ℕ), checkChunk 6 start codes = true → P start codes.length) →
      (∀ {start p q : ℕ}, P start p → P (start+p) q → P start (p+q)) →
      P 6400 98 := by
  subst checkChunk checkCode seeds firstValue run rev fuel revAcc
  intro P sound appendCover
  apply appendCover (p := 64) (q := 34) (sound 6400 [22611,8,35700,5,5,3,17,16,11,9,9,20,5,5,3,17,16,11,9,9,20,5,7,3,7,26,7,11,36178,3,3,7,3,7,26,7,11,36161,3,3,7,7543,7,34642,7,19796,3,7,3,7,7543,7,34642,7,19796,3,7,3,7,7509,7,26,23379,23106] (by decide +kernel))
  exact sound 6464 [3,10,19,9,4949,7,26,23362,23123,3,10,19,9,4932,7,42816,3,43072,4,43328,4,43584,5,43840,42833,3,43089,4,43345,4,43601,5,43857,44096] (by decide +kernel)

end TableChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem small_iff :
    (∀ n, 1 ≤ n → n ≤ 6 → ∀ N k, (Nat.digits 10 N).length = n →
      TakesSteps N k → k ≤ a n) ↔ H1 := by
  -- The fuel-based digits argument is from @1-13rm0d, desk note #821829.
  let dg : ℕ → ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ prev m =>
    if m = 0 then [] else m % 10 :: prev (m / 10))

  have dg_eq : ∀ f m, m < 10 ^ f → dg f m = Nat.digits 10 m := by
    intro f
    induction f with
    | zero => intro m hm; simp at hm; subst hm; simp [dg]
    | succ f ih =>
      intro m hm
      by_cases h0 : m = 0
      · subst h0; simp [dg]
      · change (if m = 0 then [] else m % 10 :: dg f (m / 10)) = _
        rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih]
        rw [pow_succ] at hm; omega

  /- Reverse decimal digits by accumulating digits from the units end. -/
  let revAcc : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ z => z) (fun _ prev m z =>
    if m = 0 then z else prev (m / 10) (10 * z + m % 10))

  have revAcc_eq (f m z : ℕ) :
      revAcc f m z = Nat.ofDigits 10 (dg f m).reverse + 10 ^ (dg f m).length * z := by
    induction f generalizing m z with
    | zero => simp [revAcc, dg]
    | succ f ih =>
      by_cases h : m = 0
      · simp [revAcc, dg, h]
      · change (if m = 0 then z else revAcc f (m/10) (10*z + m%10)) =
          Nat.ofDigits 10 (if m = 0 then [] else m%10 :: dg f (m/10)).reverse +
          10 ^ (if m = 0 then [] else m%10 :: dg f (m/10)).length * z
        simp only [if_neg h, ih, Nat.ofDigits_reverse_cons, List.length_cons, pow_succ]
        ring

  let fuel (m : ℕ) : ℕ :=
    if m < 10^9 then 9 else if m < 10^18 then 18 else if m < 10^32 then 32 else if m < 10^64 then 64 else m
  have fuel_bound (m : ℕ) : m < 10 ^ fuel m := by
    unfold fuel
    split <;> first | assumption | split <;> first | assumption | split <;> first | assumption | split <;> first | assumption | exact Nat.lt_pow_self (by decide)
  let rev (m : ℕ) : ℕ := revAcc (fuel m) m 0

  have rev_eq (m : ℕ) : rev m = Nat.ofDigits 10 (Nat.digits 10 m).reverse := by
    simp [rev, revAcc_eq, dg_eq (fuel m) m (fuel_bound m)]

  have pal_iff (m : ℕ) : rev m = m ↔ IsPal m := by
    rw [rev_eq, IsPal]
    constructor
    · intro h
      apply Nat.ofDigits_inj_of_len_eq (b := 10) (by decide) (by simp)
      · intro d hd
        exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
      · exact fun d hd => Nat.digits_lt_base (by decide) hd
      · rwa [Nat.ofDigits_digits]
    · intro h
      rw [h, Nat.ofDigits_digits]

  let run : ℕ → ℕ → ℕ := Nat.rec id (fun _ prev m => prev (m + rev m))

  have run_eq (j m : ℕ) : run j m = step^[j] m := by
    induction j generalizing m with
    | zero => rfl
    | succ j ih =>
      change run j (m + rev m) = _
      simp only [ih, Function.iterate_succ_apply, step, rev_eq]

  let hit : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ (prev : ℕ → Bool) (m : ℕ) =>
    let v : ℕ := rev m
    if Nat.beq v m then true else prev (m + v))

  have hit_iff (r m : ℕ) :
      hit r m = true ↔ ∃ j < r, IsPal (step^[j] m) := by
    induction r generalizing m with
    | zero => simp [hit]
    | succ r ih =>
      change (if Nat.beq (rev m) m then true else hit r (m+rev m)) = true ↔ _
      rcases Classical.em (rev m = m) with h | h
      · simp only [h, Nat.beq_refl, ↓reduceIte, true_iff]
        exact ⟨0, by omega, (pal_iff m).mp h⟩
      · rw [if_neg (show Nat.beq (rev m) m ≠ true by simpa using h), ih]
        have e : m + rev m = step m := by rw [rev_eq]; rfl
        rw [e]
        constructor
        · rintro ⟨j, hj, hp⟩
          exact ⟨j+1, by omega, by rwa [Function.iterate_succ_apply]⟩
        · rintro ⟨_ | j, hj, hp⟩
          · exact (h ((pal_iff m).mpr hp)).elim
          · exact ⟨j, by omega, by rwa [Function.iterate_succ_apply] at hp⟩


  let classCount : ℕ → ℕ := fun n => match n with
    | 1 => 9
    | 2 => 18
    | 3 => 180
    | 4 => 342
    | 5 => 3420
    | 6 => 6498
    | _ => 0
  let firstValue : ℕ → ℕ → ℕ := fun n i => match n with
    | 1 => 2 * (i + 1)
    | 2 => 11 * (i + 1)
    | 3 => 101 * (i / 10 + 1) + 20 * (i % 10)
    | 4 => 1001 * (i / 19 + 1) + 110 * (i % 19)
    | 5 => 10001 * (i / 190 + 1) + 1010 * ((i / 10) % 19) + 200 * (i % 10)
    | 6 => 100001 * (i / 361 + 1) + 10010 * ((i / 19) % 19) + 1100 * (i % 19)
    | _ => 0


  /- Seeds whose positive-step orbits account for all first-step classes not certified
  to reach a palindrome by the corresponding bound. -/
  let seeds : List ℕ := [196,879,1997,7059,9999,17190,19591,10933,10843,10553,10563,10663,10963,10583,10783,19792,10883,10983,12393,13393,15393,19793,19893,10715,10735,10965,10585,10785,10985,14995,10577,10977,10787,13097,13197,12797,10638,15297,15597,10668,12898,10969,20459,30929,30959,30389,30979,30399,40429,40069,50569,50579,60659,60289,59299,60489,60689,70949,70559,70379,80439,80049,80639,80059,80649,80069,80269,80669,80489,90379,90579,89099,89899,99999,109980,109921,150790,109951,177990,190490,190590,160891,181991,109913,109923,109963,119993,130693,140693,139993,150593,150793,157993,179993,103905,104905,119994,130494,105925,139994,107985,108985,130295,130495,129995,150195,150595,150695,108936,149995,104956,106976,108976,103986,104907,108907,101917,105917,107917,103927,104927,150096,103937,104947,108947,107967,109967,103908,109908,102918,125997,106918,150297,150397,150597,106938,101948,104958,101968,105968,107968,108978,190997,190699,199999,300709,300929,290699,399999,490299,490399,490499,499999,590899,700509,700909,700949,690399,700699,700899,790199,790499,790699,890399,890499,890699,890799,990099,990299,990499,990699,990899,999999]

  let Covered (b s : ℕ) : Prop :=
    (∃ j < b, IsPal (step^[j] s)) ∨
      ∃ w ∈ seeds, ∃ u < b, ∃ v, step^[u] s = step^[v] (step w)

  /- Codes below 64 give the exact index of a witnessed palindrome. Larger codes give a seed index
  and two iterate offsets at which the orbits meet. -/
  let checkCode (b s code : ℕ) : Bool :=
    if code < 64 then decide (code < b) && (rev (run code s) == run code s) else
      let t := code - 64
      let i := t / 256
      let u := t / 16 % 16
      let v := t % 16
      let w := seeds.getD i 0
      decide (i < seeds.length) && decide (u < b) && (run u s == run v (w + rev w))

  have check_sound (b s code : ℕ) (h : checkCode b s code = true) : Covered b s := by
    by_cases hc : code < 64
    · simp only [checkCode, if_pos hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact Or.inl ⟨code, h.1, by rw [← run_eq]; exact (pal_iff _).mp h.2⟩
    · simp only [checkCode, hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h
      obtain ⟨⟨hi, hu⟩, he⟩ := h
      let i := (code - 64) / 256
      let w := seeds.getD i 0
      -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a255437.lean#L72-L74 (via LTS Wiki)
      have hw : w ∈ seeds := by
        dsimp [w]
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      refine Or.inr ⟨w, hw, _, hu, (code-64)%16, ?_⟩
      simpa only [run_eq, w, i, rev_eq, step] using he

  let checkChunk (n start : ℕ) (codes : List ℕ) : Bool :=
    (List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun code _ prev i =>
      checkCode (a n) (firstValue n i) code && prev (i+1)) codes) start

  let Cover (n start count : ℕ) : Prop :=
    ∀ i, start ≤ i → i < start + count → Covered (a n) (firstValue n i)

  /- Interval induction follows the range-check argument in desk note #822995. -/
  have chunk_sound (n start : ℕ) (codes : List ℕ)
      (h : checkChunk n start codes = true) : Cover n start codes.length := by
    induction codes generalizing start with
    | nil => intro i hl hr; simp at hr; omega
    | cons c cs ih =>
      change (checkCode (a n) (firstValue n start) c && checkChunk n (start+1) cs) = true at h
      simp only [Bool.and_eq_true] at h
      intro i hl hr
      simp only [List.length_cons] at hr
      rcases Nat.eq_or_lt_of_le hl with rfl | hl
      · exact check_sound _ _ _ h.1
      · exact ih (start+1) h.2 i (by omega) (by omega)

  have cover_append {n start p q : ℕ} (hp : Cover n start p)
      (hq : Cover n (start + p) q) : Cover n start (p + q) := by
    intro i hlo hhi
    by_cases h : i < start+p
    · exact hp i hlo h
    · exact hq i (by omega) (by omega)

  let ready (w : ℕ) : Bool :=
    let n := (dg (fuel w) w).length
    decide (1 ≤ n) && decide (n ≤ 6) && !hit (a n) (w + rev w)

  let SmallBounds : Prop :=
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ N k, (Nat.digits 10 N).length = n → TakesSteps N k → k ≤ a n

  have necessary (h : SmallBounds) (w : ℕ) (hw : ready w = true) :
      ∀ j, ¬ IsPal (step^[j] (step w)) := by
    classical
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      dg_eq (fuel w) w (fuel_bound w), rev_eq] at hw
    obtain ⟨⟨hn1, hn6⟩, hd⟩ := hw
    intro j hj
    have hex : ∃ k, IsPal (step^[k] (step w)) := ⟨j, hj⟩
    let k := Nat.find hex
    have hk : IsPal (step^[k] (step w)) := Nat.find_spec hex
    have ht : TakesSteps w (k + 1) := by
      refine ⟨by omega, by rwa [Function.iterate_succ_apply], ?_⟩
      rintro (_ | t) ht htk
      · omega
      · rw [Function.iterate_succ_apply]
        exact Nat.find_min hex (show t < k by omega)
    have hb := h _ hn1 hn6 w (k+1) rfl ht
    have e := (hit_iff (a (Nat.digits 10 w).length) (step w)).mpr ⟨k, by omega, hk⟩
    change hit _ (step w) = false at hd
    rw [e] at hd
    contradiction

  have sufficient (h : ∀ w ∈ seeds, ∀ j, ¬ IsPal (step^[j] (step w)))
      (n N k : ℕ) (hc : Covered (a n) (step N)) (ht : TakesSteps N k) : k ≤ a n := by
    by_contra! hk
    obtain ⟨t, rfl⟩ : ∃ t, k = t+1 := ⟨k-1, by have := ht.1; omega⟩
    rcases hc with ⟨j, hj, hp⟩ | ⟨w, hw, u, hu, v, he⟩
    · apply ht.2.2 (j+1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply]
    · have hp := ht.2.1
      rw [Function.iterate_succ_apply] at hp
      obtain ⟨d, rfl⟩ : ∃ d, t = d+u := ⟨t-u, by omega⟩
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply] at hp
      exact h _ hw _ hp

  have cover1 : Cover 1 0 9 := by
    exact cert1from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 1) (chunk_sound 1) (fun hp hq => cover_append hp hq)

  have cover2 : Cover 2 0 18 := by
    exact cert2from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 2) (chunk_sound 2) (fun hp hq => cover_append hp hq)

  have cover3 : Cover 3 0 180 := by
    exact cert3from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 3) (chunk_sound 3) (fun hp hq => cover_append hp hq)

  have cover4 : Cover 4 0 342 := by
    apply cover_append (p := 256) (q := 86) (cert4from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 4) (chunk_sound 4) (fun hp hq => cover_append hp hq))
    exact cert4from256 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 4) (chunk_sound 4) (fun hp hq => cover_append hp hq)

  have cover5 : Cover 5 0 3420 := by
    apply cover_append (p := 256) (q := 3164) (cert5from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2908) (cert5from256 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2652) (cert5from512 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2396) (cert5from768 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2140) (cert5from1024 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1884) (cert5from1280 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1628) (cert5from1536 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1372) (cert5from1792 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1116) (cert5from2048 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 860) (cert5from2304 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 604) (cert5from2560 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 348) (cert5from2816 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 92) (cert5from3072 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq))
    exact cert5from3328 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 5) (chunk_sound 5) (fun hp hq => cover_append hp hq)

  have cover6 : Cover 6 0 6498 := by
    apply cover_append (p := 256) (q := 6242) (cert6from0 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 5986) (cert6from256 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 5730) (cert6from512 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 5474) (cert6from768 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 5218) (cert6from1024 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 4962) (cert6from1280 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 4706) (cert6from1536 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 4450) (cert6from1792 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 4194) (cert6from2048 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 3938) (cert6from2304 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 3682) (cert6from2560 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 3426) (cert6from2816 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 3170) (cert6from3072 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2914) (cert6from3328 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2658) (cert6from3584 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2402) (cert6from3840 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 2146) (cert6from4096 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1890) (cert6from4352 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1634) (cert6from4608 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1378) (cert6from4864 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 1122) (cert6from5120 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 866) (cert6from5376 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 610) (cert6from5632 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 354) (cert6from5888 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    apply cover_append (p := 256) (q := 98) (cert6from6144 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq))
    exact cert6from6400 (revAcc := revAcc) (fuel := fuel) (rev := rev) (run := run) (firstValue := firstValue) (seeds := seeds) (checkCode := checkCode) (checkChunk := checkChunk) (eqrevAcc := rfl) (eqfuel := rfl) (eqrev := rfl) (eqrun := rfl) (eqfirstValue := rfl) (eqseeds := rfl) (eqcheckCode := rfl) (eqcheckChunk := rfl) (Cover 6) (chunk_sound 6) (fun hp hq => cover_append hp hq)

  have all_ready : seeds.all ready = true := by
    change ([196,879,1997,7059,9999,17190,19591,10933] ++ [10843,10553,10563,10663,10963,10583,10783,19792] ++ [10883,10983,12393,13393,15393,19793,19893,10715] ++ [10735,10965,10585,10785,10985,14995,10577,10977] ++ [10787,13097,13197,12797,10638,15297,15597,10668] ++ [12898,10969,20459,30929,30959,30389,30979,30399] ++ [40429,40069,50569,50579,60659,60289,59299,60489] ++ [60689,70949,70559,70379,80439,80049,80639,80059] ++ [80649,80069,80269,80669,80489,90379,90579,89099] ++ [89899,99999,109980,109921,150790,109951,177990,190490] ++ [190590,160891,181991,109913,109923,109963,119993,130693] ++ [140693,139993,150593,150793,157993,179993,103905,104905] ++ [119994,130494,105925,139994,107985,108985,130295,130495] ++ [129995,150195,150595,150695,108936,149995,104956,106976] ++ [108976,103986,104907,108907,101917,105917,107917,103927] ++ [104927,150096,103937,104947,108947,107967,109967,103908] ++ [109908,102918,125997,106918,150297,150397,150597,106938] ++ [101948,104958,101968,105968,107968,108978,190997,190699] ++ [199999,300709,300929,290699,399999,490299,490399,490499] ++ [499999,590899,700509,700909,700949,690399,700699,700899] ++ [790199,790499,790699,890399,890499,890699,890799,990099] ++ [990299,990499,990699,990899,999999]).all ready = true
    simp only [List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  change SmallBounds ↔ ∀ w ∈ seeds, ∀ j, ¬ IsPal (step^[j] (step w))
  constructor
  · intro hs w hw
    exact necessary hs w (List.all_eq_true.mp all_ready w hw)
  · intro h n hn1 hn6 N k hN ht
    obtain ⟨i, hi, he⟩ := firstValue_complete n N hn1 hn6 hN
    apply sufficient h n N k _ ht
    rw [he]
    have hall : Cover n 0 (classCount n) := by
      interval_cases n
      · exact cover1
      · exact cover2
      · exact cover3
      · exact cover4
      · exact cover5
      · exact cover6
    exact hall i (by omega) (by simpa using hi)

theorem main : H1 → H2 → OMA.R_oeis_a072217_R1.H2 := by
  intro h1 h2 n hn1 hn18 N k hN ht
  by_cases hn : n ≤ 6
  · exact small_iff.mpr h1 n hn1 hn N k hN ht
  · exact h2 n (by omega) hn18 N k hN ht


end OMA.R_oeis_a072217_R1_H2_R1
