import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Mathlib

/-!
# Exact middle interval from 0 through 4,718,592

Each signed segment is verified in consecutive prime groups; their scalar totals and boundary states compose to the original signed-prefix calculation. The original prime sieve is due to @tushargupta-hy. @tharunekam specialized the signed intervals for @VestigeClub’s reduction of Khai-Hoan Nguyen-Dang’s counterexample.
-/

section
/-!
# Cumulative population counts for the W844 middle-sieve certificates

The W844 proportional special-leaf counts use the segmented sieve formalized by
@tushargupta-hy. This evaluator adds the bit count of the newly exposed interval
at each requested prefix. An out-of-order request uses the original count.
-/

namespace W844.PrefixSlices

open Finset

/-- Number of set bits of `mask` below `length`. -/
def rank (mask length : ℕ) : ℕ :=
  ((range length).filter fun i => mask.testBit i).card

theorem rank_add (mask start width : ℕ) :
    rank mask (start + width) = rank mask start + rank (mask >>> start) width := by
  simp only [rank, card_filter, sum_range_add, Nat.testBit_shiftRight]

section

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)

/-- Advance one known prefix rank and fall back on the original oracle outside the certified interval. -/
def advance (mask previous next count : ℕ) : ℕ :=
  if previous ≤ next ∧ next ≤ limit then
    count + chunk (mask >>> previous) (next - previous)
  else
    chunk mask next

variable (spec : ∀ mask length, length ≤ limit → chunk mask length = rank mask length)

include spec in
theorem advance_correct (mask previous next count : ℕ) (hc : count = chunk mask previous) :
    advance chunk limit mask previous next count = chunk mask next := by
  unfold advance
  split_ifs with h
  · have hprev := h.1.trans h.2
    have hwidth : next - previous ≤ limit := by omega
    rw [hc, spec mask previous hprev, spec (mask >>> previous) (next - previous) hwidth,
      spec mask next h.2, ← rank_add]
    rw [show previous + (next - previous) = next by omega]
  · rfl

structure State where
  length : ℕ
  count : ℕ
  total : ℕ

/-- Sweep any ordering of requests. Consecutive increasing requests use disjoint bit slices. -/
def sweep (mask : ℕ) (lengthOf : ℕ → ℕ) : List ℕ → State → State
  | [], state => state
  | term :: rest, state =>
    let length := lengthOf term
    let count := advance chunk limit mask state.length length state.count
    sweep mask lengthOf rest ⟨length, count, state.total + count⟩

include spec in
theorem sweep_correct (mask : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) (state : State)
    (hc : state.count = chunk mask state.length) :
    let result := sweep chunk limit mask lengthOf terms state
    result.count = chunk mask result.length ∧
      result.total = state.total + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  induction terms generalizing state with
  | nil => simpa [sweep] using hc
  | cons n terms ih =>
    let length := lengthOf n
    let count := advance chunk limit mask state.length length state.count
    let next : State := ⟨length, count, state.total + count⟩
    have hcount : count = chunk mask length := advance_correct chunk limit spec _ _ _ _ hc
    have hnext : next.count = chunk mask next.length := hcount
    obtain ⟨hr, ht⟩ := ih next hnext
    exact ⟨hr, by
      change (sweep chunk limit mask lengthOf terms next).total =
        state.total + ((chunk mask length) + (terms.map (fun n => chunk mask (lengthOf n))).sum)
      rw [ht]
      change (state.total + count) + _ = _
      rw [hcount, Nat.add_assoc]⟩

/-- Sum the requested ranks, including a full segment repeated `weight` times. -/
def weighted (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) : ℕ :=
  let state := sweep chunk limit mask lengthOf terms.reverse ⟨0, chunk mask 0, 0⟩
  if weight = 0 then state.total
  else state.total + weight * advance chunk limit mask state.length width state.count

include spec in
theorem weighted_correct (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) :
    weighted chunk limit mask width weight lengthOf terms =
      weight * chunk mask width + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  let init : State := ⟨0, chunk mask 0, 0⟩
  let state := sweep chunk limit mask lengthOf terms.reverse init
  obtain ⟨hr, ht⟩ := sweep_correct chunk limit spec mask lengthOf terms.reverse init rfl
  have counted : state.count = chunk mask state.length := hr
  have total : state.total = (terms.map (fun n => chunk mask (lengthOf n))).sum := by
    simpa only [init, Nat.zero_add, List.map_reverse, List.sum_reverse] using ht
  have full := advance_correct chunk limit spec mask state.length width state.count counted
  change (if weight = 0 then state.total else
      state.total + weight * advance chunk limit mask state.length width state.count) = _
  split_ifs with h
  · simp [h, total]
  · rw [full, total, Nat.add_comm]

end

end W844.PrefixSlices
end

section
/-!
# Signed prefix events and the first nonempty rough rows

A signed prefix whose exclusive endpoint is q contributes on all earlier cells.
Sweeping the events in order makes the weight constant between consecutive
endpoints. The telescoping identity holds for any prefix functional.
-/

namespace W844.RowEvents

def total : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (_, c) :: tail => c + total tail

def prefixSum (P : ℕ → ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => c * P q + prefixSum P tail

def sweep (P : ℕ → ℤ) (start : ℕ) (active : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => active * (P q - P start) + sweep P q (active-c) tail

theorem sweep_correct (P : ℕ → ℤ) (events : List (ℕ × ℤ)) (start : ℕ) :
    sweep P start (total events) events = prefixSum P events - total events * P start := by
  induction events generalizing start with
  | nil => simp [total, prefixSum, sweep]
  | cons entry tail ih =>
    rcases entry with ⟨q, c⟩
    simp only [total, prefixSum, sweep]
    rw [show c + total tail - c = total tail by ring, ih]
    ring

theorem from_zero (P : ℕ → ℤ) (zero : P 0 = 0) (events : List (ℕ × ℤ)) :
    sweep P 0 (total events) events = prefixSum P events := by
  simp [sweep_correct, zero]

end W844.RowEvents
end

section
/-! Integrate both signs of a special-leaf sum in a single pass over the mask. -/

namespace W844.JoinedSlices
open W844.RowEvents W844.PrefixSlices

abbrev Event := ℕ × ℤ

def mergeEvents : ℕ → List Event → List Event → List Event
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x :: xs, [] => x :: xs
  | n+1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeEvents n xs (y :: ys)
    else y :: mergeEvents n (x :: xs) ys

theorem prefix_append (P : ℕ → ℤ) (xs ys : List Event) :
    prefixSum P (xs ++ ys) = prefixSum P xs + prefixSum P ys := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih =>
    obtain ⟨q,c⟩ := x
    simp [prefixSum, ih, add_assoc]

theorem prefix_merge (P : ℕ → ℤ) (fuel : ℕ) (xs ys : List Event) :
    prefixSum P (mergeEvents fuel xs ys) = prefixSum P xs + prefixSum P ys := by
  induction fuel generalizing xs ys with
  | zero => exact prefix_append P xs ys
  | succ n ih =>
    cases xs with
    | nil => simp [mergeEvents, prefixSum]
    | cons x xs =>
      rcases x with ⟨q,c⟩
      cases ys with
      | nil => simp [mergeEvents, prefixSum]
      | cons y ys =>
        rcases y with ⟨r,d⟩
        by_cases h : q ≤ r
        · simp [mergeEvents, h, prefixSum, ih, add_assoc]
        · simp [mergeEvents, h, prefixSum, ih]; ring

theorem constant_events (P : ℕ → ℤ) (c : ℤ) (xs : List ℕ) :
    prefixSum P (xs.map (fun x => (x,c))) = c * (xs.map P).sum := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih => simp [prefixSum, ih, mul_add]

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)
variable (spec : ∀ mask n, n ≤ limit → chunk mask n = rank mask n)

/-- Only count a disjoint slice when the two endpoints are within its certified extent. -/
def difference (mask a b : ℕ) : ℤ :=
  if a ≤ b ∧ b ≤ limit then (chunk (mask >>> a) (b-a) : ℤ)
  else (chunk mask b : ℤ) - chunk mask a

include spec in
theorem difference_eq (mask a b : ℕ) :
    difference chunk limit mask a b = (chunk mask b : ℤ) - chunk mask a := by
  by_cases h : a ≤ b ∧ b ≤ limit
  · rw [difference, if_pos h]
    have add := advance_correct chunk limit spec mask a b (chunk mask a) rfl
    simp only [advance, if_pos h] at add
    have castAdd := congrArg (fun n : ℕ => (n : ℤ)) add
    push_cast at castAdd
    omega
  · simp [difference, h]

/-- A zero net coefficient bypasses the population count on the entire current interval. -/
def integrate (mask : ℕ) : List Event → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | (finish,delta) :: rest, start, active =>
    (if active = 0 then 0 else active * difference chunk limit mask start finish) +
    integrate mask rest finish (active-delta)

include spec in
theorem integrate_eq (mask : ℕ) (events : List Event) (start : ℕ) (active : ℤ) :
    integrate chunk limit mask events start active =
      W844.RowEvents.sweep (fun q => (chunk mask q : ℤ)) start active events := by
  induction events generalizing start active with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q,c⟩ := e
    simp only [integrate, W844.RowEvents.sweep]
    rw [ih]
    by_cases h : active = 0 <;> simp [h, difference_eq chunk limit spec]

def signedEvents (width : ℕ) (whole : ℤ) (positive negative : List ℕ) : List Event :=
  mergeEvents (positive.length + negative.length)
    (positive.map (fun q => (q,1))) (negative.map (fun q => (q,-1))) ++ [(width,whole)]

def joined (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ) : ℤ :=
  let events := signedEvents width whole positive negative
  integrate chunk limit mask events 0 (total events)

include spec in
theorem joined_correct (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ)
    (zero : chunk mask 0 = 0) :
    joined chunk limit mask width whole positive negative =
      whole * (chunk mask width : ℤ) +
        (positive.map (fun q => (chunk mask q : ℤ))).sum -
        (negative.map (fun q => (chunk mask q : ℤ))).sum := by
  let P : ℕ → ℤ := fun q => (chunk mask q : ℤ)
  have p0 : P 0 = 0 := by simp [P,zero]
  unfold joined
  rw [integrate_eq chunk limit spec]
  change W844.RowEvents.sweep P 0 _ _ = _
  rw [from_zero P p0]
  unfold signedEvents
  rw [prefix_append, prefix_merge, constant_events, constant_events]
  simp [prefixSum,P]; ring


theorem cast_sum (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map (fun n => (f n : ℤ))).sum = ((xs.map f).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons n xs ih => simp [ih]

theorem reversed_sum (mask : ℕ) (project : ℕ → ℕ) (xs : List ℕ) :
    ((xs.reverse.map project).map (fun q => (chunk mask q : ℤ))).sum =
      ((xs.map (fun n => chunk mask (project n))).sum : ℤ) := by
  simp only [List.map_reverse, List.sum_reverse, List.map_map]
  exact cast_sum (fun n => chunk mask (project n)) xs

include spec in
/-- Replace the two calls of the donor's weighted rank sweep, for any input ordering. -/
theorem joined_weighted (mask width positiveCount negativeCount : ℕ)
    (project : ℕ → ℕ) (positive negative : List ℕ) (zero : chunk mask 0 = 0) :
    joined chunk limit mask width ((positiveCount : ℤ) - negativeCount)
      (positive.reverse.map project) (negative.reverse.map project) =
      (weighted chunk limit mask width positiveCount project positive : ℤ) -
        weighted chunk limit mask width negativeCount project negative := by
  rw [joined_correct chunk limit spec _ _ _ _ _ zero,
      weighted_correct chunk limit spec mask width positiveCount project positive,
      weighted_correct chunk limit spec mask width negativeCount project negative,
      reversed_sum chunk, reversed_sum chunk]
  push_cast
  ring


end W844.JoinedSlices
end

section
-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

namespace W844MiddleSlice4_1.Slices

open Finset

/-- Number of set bits of `mask` below `length`. -/
def rank (mask length : ℕ) : ℕ :=
  ((range length).filter fun i => mask.testBit i).card

theorem rank_add (mask start width : ℕ) :
    rank mask (start + width) = rank mask start + rank (mask >>> start) width := by
  simp only [rank, card_filter, sum_range_add, Nat.testBit_shiftRight]

section

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)

/-- Advance one known prefix rank and fall back on the original oracle outside the certified interval. -/
def advance (mask previous next count : ℕ) : ℕ :=
  if previous ≤ next ∧ next ≤ limit then
    count + chunk (mask >>> previous) (next - previous)
  else
    chunk mask next

variable (spec : ∀ mask length, length ≤ limit → chunk mask length = rank mask length)

include spec in
theorem advance_correct (mask previous next count : ℕ) (hc : count = chunk mask previous) :
    advance chunk limit mask previous next count = chunk mask next := by
  unfold advance
  split_ifs with h
  · have hprev := h.1.trans h.2
    have hwidth : next - previous ≤ limit := by omega
    rw [hc, spec mask previous hprev, spec (mask >>> previous) (next - previous) hwidth,
      spec mask next h.2, ← rank_add]
    rw [show previous + (next - previous) = next by omega]
  · rfl

structure State where
  length : ℕ
  count : ℕ
  total : ℕ

/-- Sweep any ordering of requests. Consecutive increasing requests use disjoint bit slices. -/
def sweep (mask : ℕ) (lengthOf : ℕ → ℕ) : List ℕ → State → State
  | [], state => state
  | term :: rest, state =>
    let length := lengthOf term
    let count := advance chunk limit mask state.length length state.count
    sweep mask lengthOf rest ⟨length, count, state.total + count⟩

include spec in
theorem sweep_correct (mask : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) (state : State)
    (hc : state.count = chunk mask state.length) :
    let result := sweep chunk limit mask lengthOf terms state
    result.count = chunk mask result.length ∧
      result.total = state.total + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  induction terms generalizing state with
  | nil => simpa [sweep] using hc
  | cons n terms ih =>
    let length := lengthOf n
    let count := advance chunk limit mask state.length length state.count
    let next : State := ⟨length, count, state.total + count⟩
    have hcount : count = chunk mask length := advance_correct chunk limit spec _ _ _ _ hc
    have hnext : next.count = chunk mask next.length := hcount
    obtain ⟨hr, ht⟩ := ih next hnext
    exact ⟨hr, by
      change (sweep chunk limit mask lengthOf terms next).total =
        state.total + ((chunk mask length) + (terms.map (fun n => chunk mask (lengthOf n))).sum)
      rw [ht]
      change (state.total + count) + _ = _
      rw [hcount, Nat.add_assoc]⟩

/-- Sum the requested ranks, including a full segment repeated `weight` times. -/
def weighted (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) : ℕ :=
  let state := sweep chunk limit mask lengthOf terms.reverse ⟨0, chunk mask 0, 0⟩
  if weight = 0 then state.total
  else state.total + weight * advance chunk limit mask state.length width state.count

include spec in
theorem weighted_correct (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) :
    weighted chunk limit mask width weight lengthOf terms =
      weight * chunk mask width + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  let init : State := ⟨0, chunk mask 0, 0⟩
  let state := sweep chunk limit mask lengthOf terms.reverse init
  obtain ⟨hr, ht⟩ := sweep_correct chunk limit spec mask lengthOf terms.reverse init rfl
  have counted : state.count = chunk mask state.length := hr
  have total : state.total = (terms.map (fun n => chunk mask (lengthOf n))).sum := by
    simpa only [init, Nat.zero_add, List.map_reverse, List.sum_reverse] using ht
  have full := advance_correct chunk limit spec mask state.length width state.count counted
  change (if weight = 0 then state.total else
      state.total + weight * advance chunk limit mask state.length width state.count) = _
  split_ifs with h
  · simp [h, total]
  · rw [full, total, Nat.add_comm]

end

end W844MiddleSlice4_1.Slices


namespace W844MiddleSlice4_1

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
open H2Seg
namespace H2Small
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
end H2Phi
end

section
open Finset ArithmeticFunction
open H2Phi
namespace H2Lmo
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
end H2Lmo
end

section
open Finset
open H2Seg H2Small H2Mu H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
open H2Phi H2Seg H2Pop
namespace H2Count
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
namespace H2Primes
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
namespace H2SegT
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
end H2Middle
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega
theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)
end H2P2
end

section
open Finset
open H2Enum H2Glue H2P2 H2SegT
namespace H2EasyI
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
end H2MiddleSweep
end

section
open H2TargetOrd
namespace W844Order
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end W844Order
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
end H2MiddlePrune
end

section
open W844Order
open Finset H2Lmo H2EasyI
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
end H2Finish
end

section
open W844Order
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (16384,16,10,65535), (32768,16,11,65535),
   (65534,16,12,65535), (65536,17,12,131071), (131072,18,13,262143),
   (262144,19,14,524287), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
end H1P2E
end

section
open W844Order
open Finset H2Lmo H2Middle H2MiddleRange H2MiddleTotal H2MiddleSweep H2MiddlePrune H2MiddleChain
open H2SegT H2Phi H2Masks H2Enum H2Seg H2Demo H2Pop H2EasyI H2TargetOrd H2Glue H2Count
namespace W844MiddleExact
noncomputable def chunkExact (T u : ℕ) : ℕ :=
  Bool.rec (H1P2E.ecnt (Nat.mod T (Nat.pow 2 u)) u) 0 (Nat.beq u 0)
theorem chunkExact_spec {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (hS : S ≤ 524286) :
    Fc r (A+u) ≡ Fc r A + chunkExact T u [MOD 0] := by
  have he : cntBits (T % 2^u) u = ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hj, _, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩
    · rintro ⟨hj, hs⟩; exact ⟨hj, hj, (ht j (by omega)).mpr hs⟩
  have hc : Fc r (A+u) = Fc r A + ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  apply Nat.ModEq.add_left
  unfold chunkExact
  cases hb : Nat.beq u 0 with
  | true =>
    have : u = 0 := Nat.eq_of_beq_eq_true hb
    subst u
    simp [Nat.ModEq]
  | false =>
    have e := H1P2E.ecnt_spec (u := T % 2^u) (l := u) (N := u)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (hu.trans hS) le_rfl
    show _ ≡ H1P2E.ecnt (T % 2^u) u [MOD 0]
    rw [e,he]
theorem chunkExact_zero (T : ℕ) : chunkExact T 0 = 0 := rfl
theorem chunkExact_clip {T A S r : ℕ} (ht : Matches T A S r) (hS : S ≤ 524286) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunkExact T (clip A S t) [MOD 0] := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le],
      chunkExact_zero, Nat.add_zero]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunkExact_spec ht (min_le_left ..) hS
noncomputable def cutCountE (B a b : ℕ) :=
  H1P2E.ecnt (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)
theorem cutCountE_ok {B a b : ℕ} (hb : b - a ≤ 524286) : cutCountE B a b = (bits B a b).card := by
  unfold cutCountE
  show H1P2E.ecnt ((B >>> a) % 2^(b-a)) (b-a) = _
  rw [H1P2E.ecnt_spec (N := b - a) (Nat.mod_lt _ (Nat.two_pow_pos _)) hb le_rfl]
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def pieceExact (T B w a b A S : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountE B a u) (chunkExact T S))
    (lsum (fun n => chunkExact T (Nat.sub (target w n) A)) (ivalA B u v))
theorem pieceExact_ok {T B w a b A S k : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ 524286) (hS : S ≤ 524286) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + pieceExact T B w a b A S [MOD 0] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunkExact T (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD 0] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunkExact_clip ht hS _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunkExact T S := by
    trans ∑ _n ∈ bits B a u, chunkExact T S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunkExact T _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunkExact T _ = _
    rw [hz, chunkExact_zero]
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunkExact T (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunkExact T (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunkExact T _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  rw [cutCountE_ok (B := B) (a := a) (b := u) (by omega)]
  exact Nat.ModEq.refl _
noncomputable def incrementExact (x y r A S T P N R : ℕ) : ℤ :=
  (pieceExact T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
   pieceExact T (N &&& R) (x/r) (y/r+1) (y+1) A S
theorem level_stepExact {x y r A S T P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ 524286) (hS : S ≤ 524286) :
    level x y r (A+S) P N R ≡ level x y r A P N R + incrementExact x y r A S T P N R [ZMOD 0] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := pieceExact_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, incrementExact, signTotal] <;> ring
noncomputable def sweepExact (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then incrementExact x y p A S T P N R' else 0
    val + sweepExact x y A S P N ps (clr A T p (depthOf S p) S) R'
theorem sweep_stepExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_stepExact (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS
    simp only [total, List.map_cons, List.sum_cons, sweepExact] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (0:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
noncomputable def fastSweepExact (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementExact x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_okExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweepExact x y A S P N ps T (prior y a PL) ≡
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_stepExact (P := P) (N := N) (x := x) hPL hb hy hS (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweepExact, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
noncomputable def blockValueExact (x y Re s A S : ℕ) : ℤ :=
  fastSweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def runExact (x y Re s S : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueExact x y Re s a S) (ih (Nat.add a S))) n A
theorem chainExact {x y Re s S : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1)
    (hS : S ≤ 524286) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + runExact x y Re s S n A [ZMOD 0] := by
  induction n generalizing A with
  | zero => simp [runExact, Int.ModEq]
  | succ n ih =>
    have hPL := primes_ok hy0 hy1
    have h := sweep_stepExact (x := x) (A := A) (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl
      (covers hPL hsort hRe) (initial A S)
    have hf : blockValueExact x y Re s A S ≡ sweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
        (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y)) [ZMOD 0] :=
      fast_okExact (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' : state x y Re s (A+S) ≡ state x y Re s A + blockValueExact x y Re s A S [ZMOD 0] :=
      h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValueExact x y Re s A S + runExact x y Re s S n (A+S)) [ZMOD 0]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
/-- The original kernel popcount counts precisely the bits below the specified prefix. -/
theorem chunk_rank (mask length : ℕ) (bound : length ≤ 524286) :
    chunkExact mask length = W844MiddleSlice4_1.Slices.rank mask length := by
  by_cases hzero : length = 0
  · subst length
    simp [chunkExact, W844MiddleSlice4_1.Slices.rank]
  · have hb : Nat.beq length 0 = false := by
      cases h : Nat.beq length 0 with
      | false => rfl
      | true => exact False.elim (hzero (Nat.eq_of_beq_eq_true h))
    unfold chunkExact
    rw [hb]
    change H1P2E.ecnt (mask % 2^length) length = _
    rw [H1P2E.ecnt_spec (N := length) (Nat.mod_lt _ (Nat.two_pow_pos _)) bound le_rfl]
    unfold H2Pop.cntBits W844MiddleSlice4_1.Slices.rank
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
      Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- Traverse increasing prefix lengths and count each newly exposed interval once. -/
noncomputable def pieceSlices (T B w a b A S : ℕ) : ℕ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  W844MiddleSlice4_1.Slices.weighted chunkExact 524286 T S (cutCountE B a u)
    (fun n => target w n - A) (ivalA B u v)

theorem pieceSlices_eq (T B w a b A S : ℕ) :
    pieceSlices T B w a b A S = pieceExact T B w a b A S := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  let lengthOf := fun n => target w n - A
  let terms := ivalA B u v
  have swept := W844MiddleSlice4_1.Slices.weighted_correct chunkExact 524286 chunk_rank
    T S (cutCountE B a u) lengthOf terms
  have sumForm := congrArg (fun total : ℕ => cutCountE B a u * chunkExact T S + total)
    (H2Glue.lsum_eq (fun n => chunkExact T (lengthOf n)) terms).symm
  exact swept.trans sumForm

noncomputable def incrementSlices (x y r A S T P N R : ℕ) : ℤ :=
  (pieceSlices T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
    pieceSlices T (N &&& R) (x/r) (y/r+1) (y+1) A S

theorem incrementSlices_eq (x y r A S T P N R : ℕ) :
    incrementSlices x y r A S T P N R = incrementExact x y r A S T P N R := by
  simp only [incrementSlices, incrementExact, pieceSlices_eq]

noncomputable def fastSweepSlices (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementSlices x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R

theorem fastSweepSlices_eq (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) :
    fastSweepSlices x y A S P N ps T R = fastSweepExact x y A S P N ps T R := by
  induction ps generalizing T R with
  | nil => rfl
  | cons p ps ih =>
    let next := nextR R y p
    let cleared := clr A T p (depthOf S p) S
    change (if Nat.ble (x / p / (2*A+1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S T P N next else 0) +
        fastSweepSlices x y A S P N ps cleared next) =
      (if Nat.ble (x / p / (2*A+1)) p then 0 else
        (if 17 ≤ p then incrementExact x y p A S T P N next else 0) +
        fastSweepExact x y A S P N ps cleared next)
    rw [incrementSlices_eq, ih]

end W844MiddleExact
end

section
open W844Order
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace W844Large4
def PLm : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NLm : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RLm : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := by decide +kernel
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepSlices 30110134441897 31110 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A
theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [W844MiddleExact.fastSweepSlices_eq, PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 A S)
        (W844MiddleExact.runExact 30110134441897 31110 2343 175 S n (Nat.add A S))
    rw [hb, ih]
abbrev At (A : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 A = v
theorem beginState : At 0 0 := start _ _ _ _
theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175)
    (by decide) (by decide) sorted31110 (by decide) hS n A
  have eqStep : state 30110134441897 31110 2343 175 (A+n*S) =
      state 30110134441897 31110 2343 175 A + W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
    exact Int.modEq_zero_iff.mp hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
end W844Large4
end

section
open Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep
open H2MiddleChain H2TargetOrd H2SegT H2Count

namespace PublicPrefix

noncomputable def entries (y r : ℕ) (z : ℤ) : Finset ℕ :=
  (Ico (y / r + 1) (y + 1)).filter
    (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, r < q)

noncomputable def signed (x y r A : ℕ) (z : ℤ) : ℕ :=
  ∑ j ∈ entries y r z, ((range (min ((x / r / j + 1) / 2) A)).filter
    (fun i => ∀ m < r, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card

noncomputable def part (x y Re A : ℕ) : ℤ :=
  ∑ p ∈ (Ico 17 Re).filter Nat.Prime, ((signed x y p A 1 : ℤ) - signed x y p A (-1))

theorem rough_iff {y r n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hn : n ≤ y) :
    (rough y r PL).testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q := by
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  unfold rough
  rw [testBit_roughMask (by omega) hpos]
  constructor
  · intro h q hq
    by_contra hc
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
    exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
  · intro h p hp hpd
    obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
    have hpp := ((hPL.mem p).mp hpl).1
    have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
    simp at hpr; omega

theorem sign_eq {x y r A mask : ℕ} {z : ℤ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hsign : ∀ j ≤ y, mask.testBit j = true ↔ 1 ≤ j ∧ Squarefree j ∧ moebius j = z) :
    signTotal x y r A mask (rough y r PL) = signed x y r A z := by
  have hset : bits (mask &&& rough y r PL) (y / r + 1) (y + 1) = entries y r z := by
    ext j
    by_cases hb : j ∈ Ico (y / r + 1) (y + 1)
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hb
      have h1 : 1 ≤ j := (Nat.succ_le_succ (Nat.zero_le (y / r))).trans hlo
      have h2 : j ≤ y := by omega
      simp only [bits, entries, mem_filter, hb, true_and, Nat.testBit_and, Bool.and_eq_true,
        hsign j h2, rough_iff (r := r) hPL h1 h2, h1, true_and]
    · simp [bits, entries, hb]
  unfold signTotal prefixTotal signed
  rw [hset] <;> rfl

theorem part_eq_state (x y Re s A : ℕ) (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y + 1) (hs : ∀ m, m * m < y + 1 → m < s + 2) :
    part x y Re A = state x y Re s A := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  unfold part
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro p hp
  by_cases h : 17 ≤ p
  · simp only [if_pos h, level]
    rw [sign_eq (mask := posMask y s (primes y)) (z := (1 : ℤ)) hPL
          (fun j hj => testBit_posMask hPL hs hj),
        sign_eq (mask := negMask y s (primes y)) (z := (-1 : ℤ)) hPL
          (fun j hj => testBit_negMask hPL hs hj)]
  · simp [h]

end PublicPrefix
end

end W844MiddleSlice4_1
end

section
/-!
# Reuse sieve data across consecutive W844 segments of the same width

The complementary periodic pattern is the one in @tushargupta-hy's segmented sieve.
The W844 endpoint masks and the special-leaf ordering are unchanged. Each prepared row
contains the values that depend on the prime and the shared width. The starting offset
is supplied only when the segment is evaluated.
-/

namespace W844MiddleSlice4_1.Prepared

open H2Seg H2Demo H2MiddleSweep W844MiddleExact

structure PrimeRow where
  prime : ℕ
  quotient : ℕ
  lower : ℕ
  pattern : ℕ
  positive : ℕ
  negative : ℕ

/-- Prepare the two rough masks and the alignment-independent composite mask. -/
def rows (x y S P N : ℕ) : List ℕ → ℕ → List PrimeRow
  | [], _ => []
  | p :: ps, rough =>
    let next := nextR rough y p
    let row : PrimeRow :=
      ⟨p, x / p, y / p + 1, cpat p (depthOf S p) (S + p), P &&& next, N &&& next⟩
    row :: rows x y S P N ps next

/-- Evaluate one segment using the common prime rows. -/
noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2 * A + 1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        (pieceSlices mask row.positive row.quotient row.lower (y + 1) A S : ℤ)
        - pieceSlices mask row.negative row.quotient row.lower (y + 1) A S
        else 0
      let phase := (A + (row.prime + 1) / 2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (x y A S P N : ℕ) (ps : List ℕ) (rough mask : ℕ) :
    evaluate y A S (rows x y S P N ps rough) mask =
      fastSweepSlices x y A S P N ps mask rough := by
  induction ps generalizing rough mask with
  | nil => rfl
  | cons p ps ih =>
    let next := nextR rough y p
    let cleared := clr A mask p (depthOf S p) S
    change (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          evaluate y A S (rows x y S P N ps next) cleared) =
      (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          fastSweepSlices x y A S P N ps cleared next)
    rw [ih]

/-- All segments in this run share the same prepared data and initial all-ones mask. -/
noncomputable def many (y S : ℕ) (shared : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, A => evaluate y A S shared initial + many y S shared initial n (A + S)

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    change evaluate 31110 A S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) +
      run S n (A + S) = blockL A S + runL S n (A + S)
    rw [evaluate_eq, ih] <;> rfl

end W844MiddleSlice4_1.Prepared
end

section
namespace W844MiddleSlice4_1.Joined

open H2MiddleRange H2EasyI W844MiddleExact Prepared

/-- Combine the two sign masks already cached in this prepared prime row. -/
noncomputable def piece (mask positive negative w a b A S : ℕ) : ℤ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  let project := fun n => target w n - A
  W844.JoinedSlices.joined chunkExact 524286 mask S
    ((cutCountE positive a u : ℤ) - cutCountE negative a u)
    ((ivalA positive u v).reverse.map project) ((ivalA negative u v).reverse.map project)

theorem piece_eq (mask positive negative w a b A S : ℕ) :
    piece mask positive negative w a b A S =
      (pieceSlices mask positive w a b A S : ℤ) - pieceSlices mask negative w a b A S := by
  unfold piece pieceSlices
  have spec (m n : ℕ) (bound : n ≤ 524286) :
      chunkExact m n = W844.PrefixSlices.rank m n := chunk_rank m n bound
  let u := cut w a b (A+S)
  let v := cut w a b A
  have transported := W844.JoinedSlices.joined_weighted chunkExact 524286 spec mask S
    (cutCountE positive a u) (cutCountE negative a u) (fun n => target w n - A)
    (ivalA positive u v) (ivalA negative u v) (chunkExact_zero mask)
  simp only [W844.PrefixSlices.weighted_correct chunkExact 524286 spec] at transported
  simp only [W844MiddleSlice4_1.Slices.weighted_correct chunkExact 524286 chunk_rank]
  exact transported

noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2*A+1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        piece mask row.positive row.negative row.quotient row.lower (y+1) A S else 0
      let phase := (A + (row.prime+1)/2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (y A S : ℕ) (rows : List PrimeRow) (mask : ℕ) :
    evaluate y A S rows mask = Prepared.evaluate y A S rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rest ih => simp only [evaluate, Prepared.evaluate, piece_eq, ih]

noncomputable def many (y S : ℕ) (rows : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, A => evaluate y A S rows initial + many y S rows initial n (A+S)

theorem many_eq (y S : ℕ) (rows : List PrimeRow) (initial n A : ℕ) :
    many y S rows initial n A = Prepared.many y S rows initial n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [many, Prepared.many, evaluate_eq, ih]

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  unfold run
  rw [many_eq]
  exact Prepared.run_eq S n A

end W844MiddleSlice4_1.Joined
end

namespace W844MiddleSlice4_1.SegmentSplit
open H2Seg H2Demo H2MiddleSweep

structure Result where
  rough : ℕ
  mask : ℕ
  total : ℤ
  stopped : Bool
deriving DecidableEq

noncomputable def block (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → Result
  | [], rough, mask => ⟨rough, mask, 0, false⟩
  | p :: rest, rough, mask =>
    let w := x / p
    if Nat.ble (w / (2*A+1)) p then ⟨rough, mask, 0, true⟩ else
    let next := nextR rough y p
    let positive := P &&& next
    let negative := N &&& next
    let phase := (A + (p+1)/2) % p
    let kept := mask &&& (cpat p (depthOf S p) (S+p) >>> phase)
    let contribution := if 17 ≤ p then
      Joined.piece mask positive negative w (y/p+1) (y+1) A S else 0
    let following := block x y A S P N rest next kept
    ⟨following.rough, following.mask, contribution + following.total, following.stopped⟩

theorem append_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m : ℕ) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      let result := block x y A S P N ps r m
      result.total + if result.stopped then 0 else
        Joined.evaluate y A S (Prepared.rows x y S P N qs result.rough) result.mask := by
  induction ps generalizing r m with
  | nil => simp [block]
  | cons p ps ih =>
    simp only [List.cons_append, Prepared.rows, Joined.evaluate, block]
    split
    · simp_all
    · simp_all [Int.add_assoc]

theorem continue_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m nr nm : ℕ)
    (v : ℤ) (h : block x y A S P N ps r m = ⟨nr, nm, v, false⟩) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      v + Joined.evaluate y A S (Prepared.rows x y S P N qs nr) nm := by
  rw [append_block, h]
  rfl

end W844MiddleSlice4_1.SegmentSplit

namespace W844MiddleSlice4_1.ScalarBlockChain
open H2Seg H2Demo H2MiddleSweep SegmentSplit

structure Boundary where
  rough : Nat
  mask : Nat
  stopped : Bool
deriving DecidableEq

def advance (x y A S : Nat) : List Nat → Nat → Nat → Boundary
  | [], r, m => ⟨r,m,false⟩
  | p :: rest, r, m =>
    if Nat.ble ((x/p)/(2*A+1)) p then ⟨r,m,true⟩ else
      let phase := (A + (p+1)/2) % p
      advance x y A S rest (nextR r y p)
        (m &&& (cpat p (depthOf S p) (S+p) >>> phase))

def boundary (result : Result) : Boundary :=
  ⟨result.rough,result.mask,result.stopped⟩

theorem advance_eq (x y A S P N : Nat) (ps : List Nat) (r m : Nat) :
    boundary (block x y A S P N ps r m) = advance x y A S ps r m := by
  induction ps generalizing r m with
  | nil => rfl
  | cons p ps ih =>
    simp only [block, advance]
    split
    · rfl
    · exact ih _ _

def forward (x y A S : Nat) (st : Boundary) (ps : List Nat) : Boundary :=
  if st.stopped then st else advance x y A S ps st.rough st.mask

noncomputable def score (x y A S P N : Nat) (st : Boundary) (ps : List Nat) : Int :=
  if st.stopped then 0 else (block x y A S P N ps st.rough st.mask).total

noncomputable def remaining (x y A S P N : Nat) (st : Boundary) (ps : List Nat) : Int :=
  if st.stopped then 0 else Joined.evaluate y A S (Prepared.rows x y S P N ps st.rough) st.mask

theorem split_score (x y A S P N : Nat) (st : Boundary) (ps qs : List Nat) :
    remaining x y A S P N st (ps ++ qs) =
      score x y A S P N st ps + remaining x y A S P N (forward x y A S st ps) qs := by
  cases st with
  | mk r m stopped =>
    cases stopped with
    | true => simp [remaining, score, forward]
    | false =>
      simp only [remaining, score, forward, Bool.false_eq_true, ↓reduceIte]
      rw [append_block, ← advance_eq (P := P) (N := N)]
      rfl

def terms : List (List Nat × Int) → List Nat
  | [] => []
  | (ps,_) :: rest => ps ++ terms rest

def total : List (List Nat × Int) → Int
  | [] => 0
  | (_,v) :: rest => v + total rest

noncomputable def Checked (x y A S P N : Nat) :
    Boundary → List (List Nat × Int) → Prop
  | _, [] => True
  | st, (ps,v) :: rest =>
    score x y A S P N st ps = v ∧ Checked x y A S P N (forward x y A S st ps) rest

theorem collect (x y A S P N : Nat) (st : Boundary) (rows : List (List Nat × Int))
    (ok : Checked x y A S P N st rows) :
    remaining x y A S P N st (terms rows) = total rows := by
  induction rows generalizing st with
  | nil =>
    cases st with
    | mk r m stopped => cases stopped <;> rfl
  | cons row rows ih =>
    rcases row with ⟨ps,v⟩
    change remaining x y A S P N st (ps ++ terms rows) = v + total rows
    rw [split_score, ok.1, ih _ ok.2]

end W844MiddleSlice4_1.ScalarBlockChain

namespace W844MiddleSlice4_1.ScalarRows
open W844Large4 ScalarBlockChain
def p0 : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def p1 : List Nat := [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227]

def p2 : List Nat := [229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367]

def p3 : List Nat := [373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]

def p4 : List Nat := [521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661]

def p5 : List Nat := [673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829]

def p6 : List Nat := [839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009]

def p7 : List Nat := [1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171]

def p8 : List Nat := [1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327]

def p9 : List Nat := [1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523]

def p10 : List Nat := [1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697]

def p11 : List Nat := [1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879]

def p12 : List Nat := [1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081]

def p13 : List Nat := [2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269]

def p14 : List Nat := [2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]

def groups : List (List Nat) := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14]

def origin (S : Nat) : Boundary := ⟨RLm,2^S-1,false⟩

def entry (S A : Nat) : Nat → Boundary
  | 0 => origin S
  | i+1 => forward 30110134441897 31110 A S (entry S A i) (groups[i]!)

noncomputable abbrev Gate (S A i : Nat) (v : Int) : Prop :=
  score 30110134441897 31110 A S PLm NLm (entry S A i) (groups[i]!) = v

noncomputable abbrev raw (S A : Nat) : Int :=
  Joined.evaluate 31110 A S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1)

end W844MiddleSlice4_1.ScalarRows

namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rowTotals (S A : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : Int)
    (h0 : Gate S A 0 v0)
    (h1 : Gate S A 1 v1)
    (h2 : Gate S A 2 v2)
    (h3 : Gate S A 3 v3)
    (h4 : Gate S A 4 v4)
    (h5 : Gate S A 5 v5)
    (h6 : Gate S A 6 v6)
    (h7 : Gate S A 7 v7)
    (h8 : Gate S A 8 v8)
    (h9 : Gate S A 9 v9)
    (h10 : Gate S A 10 v10)
    (h11 : Gate S A 11 v11)
    (h12 : Gate S A 12 v12)
    (h13 : Gate S A 13 v13)
    (h14 : Gate S A 14 v14) : raw S A = v0 + (v1 + (v2 + (v3 + (v4 + (v5 + (v6 + (v7 + (v8 + (v9 + (v10 + (v11 + (v12 + (v13 + (v14 + (0))))))))))))))) := by
  exact collect 30110134441897 31110 A S PLm NLm (origin S) [(p0,v0),(p1,v1),(p2,v2),(p3,v3),(p4,v4),(p5,v5),(p6,v6),(p7,v7),(p8,v8),(p9,v9),(p10,v10),(p11,v11),(p12,v12),(p13,v13),(p14,v14)] ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, trivial⟩
end W844MiddleSlice4_1.ScalarRows

namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_0 : PLift (Gate 32768 0 0 (-390339317)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_1 : PLift (Gate 32768 0 1 (-543484877)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_2 : PLift (Gate 32768 0 2 (-511912993)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_3 : PLift (Gate 32768 0 3 (-506011708)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_4 : PLift (Gate 32768 0 4 (-500425084)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_5 : PLift (Gate 32768 0 5 (-494866108)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_6 : PLift (Gate 32768 0 6 (-489334780)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_7 : PLift (Gate 32768 0 7 (-483831100)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_8 : PLift (Gate 32768 0 8 (-478355068)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_9 : PLift (Gate 32768 0 9 (-472906684)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_10 : PLift (Gate 32768 0 10 (-467485948)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_11 : PLift (Gate 32768 0 11 (-462092860)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_12 : PLift (Gate 32768 0 12 (-456727420)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_13 : PLift (Gate 32768 0 13 (-451389628)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c0_14 : PLift (Gate 32768 0 14 (-186510195)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s0 : raw 32768 0 = (-6895673770 : Int) :=
  rowTotals 32768 0 (-390339317) (-543484877) (-511912993) (-506011708) (-500425084) (-494866108) (-489334780) (-483831100) (-478355068) (-472906684) (-467485948) (-462092860) (-456727420) (-451389628) (-186510195) c0_0.down c0_1.down c0_2.down c0_3.down c0_4.down c0_5.down c0_6.down c0_7.down c0_8.down c0_9.down c0_10.down c0_11.down c0_12.down c0_13.down c0_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_0 : PLift (Gate 32768 32768 0 (-394269285)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_1 : PLift (Gate 32768 32768 1 (-548196148)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_2 : PLift (Gate 32768 32768 2 (-466711350)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_3 : PLift (Gate 32768 32768 3 (-447288732)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_4 : PLift (Gate 32768 32768 4 (-444000348)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_5 : PLift (Gate 32768 32768 5 (-440711964)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_6 : PLift (Gate 32768 32768 6 (-437423580)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_7 : PLift (Gate 32768 32768 7 (-434135196)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_8 : PLift (Gate 32768 32768 8 (-430846812)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_9 : PLift (Gate 32768 32768 9 (-427558428)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_10 : PLift (Gate 32768 32768 10 (-424270044)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_11 : PLift (Gate 32768 32768 11 (-420981660)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_12 : PLift (Gate 32768 32768 12 (-417693276)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_13 : PLift (Gate 32768 32768 13 (-414404892)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c1_14 : PLift (Gate 32768 32768 14 (-171698175)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s32768 : raw 32768 32768 = (-6320189890 : Int) :=
  rowTotals 32768 32768 (-394269285) (-548196148) (-466711350) (-447288732) (-444000348) (-440711964) (-437423580) (-434135196) (-430846812) (-427558428) (-424270044) (-420981660) (-417693276) (-414404892) (-171698175) c1_0.down c1_1.down c1_2.down c1_3.down c1_4.down c1_5.down c1_6.down c1_7.down c1_8.down c1_9.down c1_10.down c1_11.down c1_12.down c1_13.down c1_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_0 : PLift (Gate 32768 65536 0 (-394046198)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_1 : PLift (Gate 32768 65536 1 (-555889346)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_2 : PLift (Gate 32768 65536 2 (-475537566)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_3 : PLift (Gate 32768 65536 3 (-429827312)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_4 : PLift (Gate 32768 65536 4 (-424090716)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_5 : PLift (Gate 32768 65536 5 (-420949788)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_6 : PLift (Gate 32768 65536 6 (-417808860)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_7 : PLift (Gate 32768 65536 7 (-414667932)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_8 : PLift (Gate 32768 65536 8 (-411527004)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_9 : PLift (Gate 32768 65536 9 (-408386076)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_10 : PLift (Gate 32768 65536 10 (-405245148)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_11 : PLift (Gate 32768 65536 11 (-402104220)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_12 : PLift (Gate 32768 65536 12 (-398963292)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_13 : PLift (Gate 32768 65536 13 (-395822364)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c2_14 : PLift (Gate 32768 65536 14 (-163998975)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s65536 : raw 32768 65536 = (-6118864797 : Int) :=
  rowTotals 32768 65536 (-394046198) (-555889346) (-475537566) (-429827312) (-424090716) (-420949788) (-417808860) (-414667932) (-411527004) (-408386076) (-405245148) (-402104220) (-398963292) (-395822364) (-163998975) c2_0.down c2_1.down c2_2.down c2_3.down c2_4.down c2_5.down c2_6.down c2_7.down c2_8.down c2_9.down c2_10.down c2_11.down c2_12.down c2_13.down c2_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_0 : PLift (Gate 32768 98304 0 (-394032683)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_1 : PLift (Gate 32768 98304 1 (-559888472)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_2 : PLift (Gate 32768 98304 2 (-482859174)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_3 : PLift (Gate 32768 98304 3 (-428138727)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_4 : PLift (Gate 32768 98304 4 (-411880512)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_5 : PLift (Gate 32768 98304 5 (-408830016)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_6 : PLift (Gate 32768 98304 6 (-405779520)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_7 : PLift (Gate 32768 98304 7 (-402729024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_8 : PLift (Gate 32768 98304 8 (-399678528)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_9 : PLift (Gate 32768 98304 9 (-396628032)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_10 : PLift (Gate 32768 98304 10 (-393577536)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_11 : PLift (Gate 32768 98304 11 (-390527040)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_12 : PLift (Gate 32768 98304 12 (-387476544)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_13 : PLift (Gate 32768 98304 13 (-384426048)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c3_14 : PLift (Gate 32768 98304 14 (-159277200)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s98304 : raw 32768 98304 = (-6005729056 : Int) :=
  rowTotals 32768 98304 (-394032683) (-559888472) (-482859174) (-428138727) (-411880512) (-408830016) (-405779520) (-402729024) (-399678528) (-396628032) (-393577536) (-390527040) (-387476544) (-384426048) (-159277200) c3_0.down c3_1.down c3_2.down c3_3.down c3_4.down c3_5.down c3_6.down c3_7.down c3_8.down c3_9.down c3_10.down c3_11.down c3_12.down c3_13.down c3_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_0 : PLift (Gate 32768 131072 0 (-394168578)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_1 : PLift (Gate 32768 131072 1 (-563312718)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_2 : PLift (Gate 32768 131072 2 (-490405323)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_3 : PLift (Gate 32768 131072 3 (-436304158)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_4 : PLift (Gate 32768 131072 4 (-406833751)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_5 : PLift (Gate 32768 131072 5 (-403194708)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_6 : PLift (Gate 32768 131072 6 (-400186260)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_7 : PLift (Gate 32768 131072 7 (-397177812)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_8 : PLift (Gate 32768 131072 8 (-394169364)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_9 : PLift (Gate 32768 131072 9 (-391160916)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_10 : PLift (Gate 32768 131072 10 (-388152468)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_11 : PLift (Gate 32768 131072 11 (-385144020)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_12 : PLift (Gate 32768 131072 12 (-382135572)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_13 : PLift (Gate 32768 131072 13 (-379127124)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c4_14 : PLift (Gate 32768 131072 14 (-157081725)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s131072 : raw 32768 131072 = (-5968554497 : Int) :=
  rowTotals 32768 131072 (-394168578) (-563312718) (-490405323) (-436304158) (-406833751) (-403194708) (-400186260) (-397177812) (-394169364) (-391160916) (-388152468) (-385144020) (-382135572) (-379127124) (-157081725) c4_0.down c4_1.down c4_2.down c4_3.down c4_4.down c4_5.down c4_6.down c4_7.down c4_8.down c4_9.down c4_10.down c4_11.down c4_12.down c4_13.down c4_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_0 : PLift (Gate 32768 163840 0 (-393599459)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_1 : PLift (Gate 32768 163840 1 (-563486382)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_2 : PLift (Gate 32768 163840 2 (-491712758)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_3 : PLift (Gate 32768 163840 3 (-438861572)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_4 : PLift (Gate 32768 163840 4 (-403029984)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_5 : PLift (Gate 32768 163840 5 (-394625952)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_6 : PLift (Gate 32768 163840 6 (-391681440)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_7 : PLift (Gate 32768 163840 7 (-388736928)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_8 : PLift (Gate 32768 163840 8 (-385792416)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_9 : PLift (Gate 32768 163840 9 (-382847904)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_10 : PLift (Gate 32768 163840 10 (-379903392)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_11 : PLift (Gate 32768 163840 11 (-376958880)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_12 : PLift (Gate 32768 163840 12 (-374014368)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_13 : PLift (Gate 32768 163840 13 (-371069856)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c5_14 : PLift (Gate 32768 163840 14 (-153743400)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s163840 : raw 32768 163840 = (-5890064691 : Int) :=
  rowTotals 32768 163840 (-393599459) (-563486382) (-491712758) (-438861572) (-403029984) (-394625952) (-391681440) (-388736928) (-385792416) (-382847904) (-379903392) (-376958880) (-374014368) (-371069856) (-153743400) c5_0.down c5_1.down c5_2.down c5_3.down c5_4.down c5_5.down c5_6.down c5_7.down c5_8.down c5_9.down c5_10.down c5_11.down c5_12.down c5_13.down c5_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_0 : PLift (Gate 32768 196608 0 (-393303206)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_1 : PLift (Gate 32768 196608 1 (-564132166)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_2 : PLift (Gate 32768 196608 2 (-493787895)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_3 : PLift (Gate 32768 196608 3 (-441715252)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_4 : PLift (Gate 32768 196608 4 (-404010612)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_5 : PLift (Gate 32768 196608 5 (-388540379)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_6 : PLift (Gate 32768 196608 6 (-385628460)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_7 : PLift (Gate 32768 196608 7 (-382729452)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_8 : PLift (Gate 32768 196608 8 (-379830444)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_9 : PLift (Gate 32768 196608 9 (-376931436)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_10 : PLift (Gate 32768 196608 10 (-374032428)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_11 : PLift (Gate 32768 196608 11 (-371133420)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_12 : PLift (Gate 32768 196608 12 (-368234412)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_13 : PLift (Gate 32768 196608 13 (-363551693)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c6_14 : PLift (Gate 32768 196608 14 (-147534330)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s196608 : raw 32768 196608 = (-5835095585 : Int) :=
  rowTotals 32768 196608 (-393303206) (-564132166) (-493787895) (-441715252) (-404010612) (-388540379) (-385628460) (-382729452) (-379830444) (-376931436) (-374032428) (-371133420) (-368234412) (-363551693) (-147534330) c6_0.down c6_1.down c6_2.down c6_3.down c6_4.down c6_5.down c6_6.down c6_7.down c6_8.down c6_9.down c6_10.down c6_11.down c6_12.down c6_13.down c6_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_0 : PLift (Gate 32768 229376 0 (-393811973)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_1 : PLift (Gate 32768 229376 1 (-566882640)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_2 : PLift (Gate 32768 229376 2 (-498439347)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_3 : PLift (Gate 32768 229376 3 (-448021671)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_4 : PLift (Gate 32768 229376 4 (-409951200)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_5 : PLift (Gate 32768 229376 5 (-388313931)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_6 : PLift (Gate 32768 229376 6 (-384785640)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_7 : PLift (Gate 32768 229376 7 (-381892968)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_8 : PLift (Gate 32768 229376 8 (-379000296)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_9 : PLift (Gate 32768 229376 9 (-376107624)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_10 : PLift (Gate 32768 229376 10 (-373214952)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_11 : PLift (Gate 32768 229376 11 (-370254364)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_12 : PLift (Gate 32768 229376 12 (-359352396)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_13 : PLift (Gate 32768 229376 13 (-332142075)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c7_14 : PLift (Gate 32768 229376 14 (-129350799)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s229376 : raw 32768 229376 = (-5791521876 : Int) :=
  rowTotals 32768 229376 (-393811973) (-566882640) (-498439347) (-448021671) (-409951200) (-388313931) (-384785640) (-381892968) (-379000296) (-376107624) (-373214952) (-370254364) (-359352396) (-332142075) (-129350799) c7_0.down c7_1.down c7_2.down c7_3.down c7_4.down c7_5.down c7_6.down c7_7.down c7_8.down c7_9.down c7_10.down c7_11.down c7_12.down c7_13.down c7_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_0 : PLift (Gate 32768 262144 0 (-393165860)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_1 : PLift (Gate 32768 262144 1 (-565685524)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_2 : PLift (Gate 32768 262144 2 (-498392990)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_3 : PLift (Gate 32768 262144 3 (-448326927)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_4 : PLift (Gate 32768 262144 4 (-411338041)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_5 : PLift (Gate 32768 262144 5 (-384986725)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_6 : PLift (Gate 32768 262144 6 (-379269000)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_7 : PLift (Gate 32768 262144 7 (-376417800)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_8 : PLift (Gate 32768 262144 8 (-373566600)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_9 : PLift (Gate 32768 262144 9 (-370715400)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_10 : PLift (Gate 32768 262144 10 (-367676465)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_11 : PLift (Gate 32768 262144 11 (-352079127)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_12 : PLift (Gate 32768 262144 12 (-318350616)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_13 : PLift (Gate 32768 262144 13 (-288897852)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c8_14 : PLift (Gate 32768 262144 14 (-112375441)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s262144 : raw 32768 262144 = (-5641244368 : Int) :=
  rowTotals 32768 262144 (-393165860) (-565685524) (-498392990) (-448326927) (-411338041) (-384986725) (-379269000) (-376417800) (-373566600) (-370715400) (-367676465) (-352079127) (-318350616) (-288897852) (-112375441) c8_0.down c8_1.down c8_2.down c8_3.down c8_4.down c8_5.down c8_6.down c8_7.down c8_8.down c8_9.down c8_10.down c8_11.down c8_12.down c8_13.down c8_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_0 : PLift (Gate 32768 294912 0 (-393177027)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_1 : PLift (Gate 32768 294912 1 (-565596198)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_2 : PLift (Gate 32768 294912 2 (-498076695)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_3 : PLift (Gate 32768 294912 3 (-448853159)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_4 : PLift (Gate 32768 294912 4 (-412220061)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_5 : PLift (Gate 32768 294912 5 (-383608722)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_6 : PLift (Gate 32768 294912 6 (-374518560)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_7 : PLift (Gate 32768 294912 7 (-371703072)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_8 : PLift (Gate 32768 294912 8 (-368887584)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_9 : PLift (Gate 32768 294912 9 (-365934462)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_10 : PLift (Gate 32768 294912 10 (-350540617)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_11 : PLift (Gate 32768 294912 11 (-314486008)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_12 : PLift (Gate 32768 294912 12 (-281711534)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_13 : PLift (Gate 32768 294912 13 (-254718817)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c9_14 : PLift (Gate 32768 294912 14 (-98717287)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s294912 : raw 32768 294912 = (-5482749803 : Int) :=
  rowTotals 32768 294912 (-393177027) (-565596198) (-498076695) (-448853159) (-412220061) (-383608722) (-374518560) (-371703072) (-368887584) (-365934462) (-350540617) (-314486008) (-281711534) (-254718817) (-98717287) c9_0.down c9_1.down c9_2.down c9_3.down c9_4.down c9_5.down c9_6.down c9_7.down c9_8.down c9_9.down c9_10.down c9_11.down c9_12.down c9_13.down c9_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_0 : PLift (Gate 32768 327680 0 (-393320243)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_1 : PLift (Gate 32768 327680 1 (-566886053)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_2 : PLift (Gate 32768 327680 2 (-501309248)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_3 : PLift (Gate 32768 327680 3 (-452369635)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_4 : PLift (Gate 32768 327680 4 (-416249957)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_5 : PLift (Gate 32768 327680 5 (-386746744)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_6 : PLift (Gate 32768 327680 6 (-372998976)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_7 : PLift (Gate 32768 327680 7 (-370182192)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_8 : PLift (Gate 32768 327680 8 (-367378224)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_9 : PLift (Gate 32768 327680 9 (-353564285)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_10 : PLift (Gate 32768 327680 10 (-318660755)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_11 : PLift (Gate 32768 327680 11 (-283958334)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_12 : PLift (Gate 32768 327680 12 (-253364813)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_13 : PLift (Gate 32768 327680 13 (-228376145)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c10_14 : PLift (Gate 32768 327680 14 (-88529971)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s327680 : raw 32768 327680 = (-5353895575 : Int) :=
  rowTotals 32768 327680 (-393320243) (-566886053) (-501309248) (-452369635) (-416249957) (-386746744) (-372998976) (-370182192) (-367378224) (-353564285) (-318660755) (-283958334) (-253364813) (-228376145) (-88529971) c10_0.down c10_1.down c10_2.down c10_3.down c10_4.down c10_5.down c10_6.down c10_7.down c10_8.down c10_9.down c10_10.down c10_11.down c10_12.down c10_13.down c10_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_0 : PLift (Gate 32768 360448 0 (-393049652)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_1 : PLift (Gate 32768 360448 1 (-567064948)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_2 : PLift (Gate 32768 360448 2 (-502535586)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_3 : PLift (Gate 32768 360448 3 (-454868393)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_4 : PLift (Gate 32768 360448 4 (-418751212)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_5 : PLift (Gate 32768 360448 5 (-390282618)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_6 : PLift (Gate 32768 360448 6 (-372205813)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_7 : PLift (Gate 32768 360448 7 (-368813400)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_8 : PLift (Gate 32768 360448 8 (-362947793)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_9 : PLift (Gate 32768 360448 9 (-325318394)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_10 : PLift (Gate 32768 360448 10 (-290667575)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_11 : PLift (Gate 32768 360448 11 (-258201987)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_12 : PLift (Gate 32768 360448 12 (-229684692)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_13 : PLift (Gate 32768 360448 13 (-207202026)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c11_14 : PLift (Gate 32768 360448 14 (-80129798)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s360448 : raw 32768 360448 = (-5221723887 : Int) :=
  rowTotals 32768 360448 (-393049652) (-567064948) (-502535586) (-454868393) (-418751212) (-390282618) (-372205813) (-368813400) (-362947793) (-325318394) (-290667575) (-258201987) (-229684692) (-207202026) (-80129798) c11_0.down c11_1.down c11_2.down c11_3.down c11_4.down c11_5.down c11_6.down c11_7.down c11_8.down c11_9.down c11_10.down c11_11.down c11_12.down c11_13.down c11_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_0 : PLift (Gate 32768 393216 0 (-392786843)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_1 : PLift (Gate 32768 393216 1 (-566996701)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_2 : PLift (Gate 32768 393216 2 (-502696091)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_3 : PLift (Gate 32768 393216 3 (-454799197)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_4 : PLift (Gate 32768 393216 4 (-419505937)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_5 : PLift (Gate 32768 393216 5 (-391417372)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_6 : PLift (Gate 32768 393216 6 (-370752679)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_7 : PLift (Gate 32768 393216 7 (-366139078)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_8 : PLift (Gate 32768 393216 8 (-342880900)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_9 : PLift (Gate 32768 393216 9 (-298208681)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_10 : PLift (Gate 32768 393216 10 (-265987368)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_11 : PLift (Gate 32768 393216 11 (-235423974)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_12 : PLift (Gate 32768 393216 12 (-209656333)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_13 : PLift (Gate 32768 393216 13 (-188549089)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c12_14 : PLift (Gate 32768 393216 14 (-72889358)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s393216 : raw 32768 393216 = (-5078689601 : Int) :=
  rowTotals 32768 393216 (-392786843) (-566996701) (-502696091) (-454799197) (-419505937) (-391417372) (-370752679) (-366139078) (-342880900) (-298208681) (-265987368) (-235423974) (-209656333) (-188549089) (-72889358) c12_0.down c12_1.down c12_2.down c12_3.down c12_4.down c12_5.down c12_6.down c12_7.down c12_8.down c12_9.down c12_10.down c12_11.down c12_12.down c12_13.down c12_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_0 : PLift (Gate 32768 425984 0 (-393456428)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_1 : PLift (Gate 32768 425984 1 (-568215071)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_2 : PLift (Gate 32768 425984 2 (-504300315)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_3 : PLift (Gate 32768 425984 3 (-456762024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_4 : PLift (Gate 32768 425984 4 (-421318565)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_5 : PLift (Gate 32768 425984 5 (-393870965)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_6 : PLift (Gate 32768 425984 6 (-370543120)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_7 : PLift (Gate 32768 425984 7 (-358706850)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_8 : PLift (Gate 32768 425984 8 (-316895763)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_9 : PLift (Gate 32768 425984 9 (-275015372)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_10 : PLift (Gate 32768 425984 10 (-244328636)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_11 : PLift (Gate 32768 425984 11 (-216373183)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_12 : PLift (Gate 32768 425984 12 (-192274382)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_13 : PLift (Gate 32768 425984 13 (-172591265)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c13_14 : PLift (Gate 32768 425984 14 (-66306279)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s425984 : raw 32768 425984 = (-4950958218 : Int) :=
  rowTotals 32768 425984 (-393456428) (-568215071) (-504300315) (-456762024) (-421318565) (-393870965) (-370543120) (-358706850) (-316895763) (-275015372) (-244328636) (-216373183) (-192274382) (-172591265) (-66306279) c13_0.down c13_1.down c13_2.down c13_3.down c13_4.down c13_5.down c13_6.down c13_7.down c13_8.down c13_9.down c13_10.down c13_11.down c13_12.down c13_13.down c13_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_0 : PLift (Gate 32768 458752 0 (-392558608)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_1 : PLift (Gate 32768 458752 1 (-565744345)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_2 : PLift (Gate 32768 458752 2 (-502406755)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_3 : PLift (Gate 32768 458752 3 (-455347938)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_4 : PLift (Gate 32768 458752 4 (-420531291)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_5 : PLift (Gate 32768 458752 5 (-391696408)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_6 : PLift (Gate 32768 458752 6 (-369256088)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_7 : PLift (Gate 32768 458752 7 (-339725305)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_8 : PLift (Gate 32768 458752 8 (-292895039)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_9 : PLift (Gate 32768 458752 9 (-253351134)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_10 : PLift (Gate 32768 458752 10 (-224890393)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_11 : PLift (Gate 32768 458752 11 (-199160571)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_12 : PLift (Gate 32768 458752 12 (-176638024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_13 : PLift (Gate 32768 458752 13 (-157612205)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c14_14 : PLift (Gate 32768 458752 14 (-60674453)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s458752 : raw 32768 458752 = (-4802488557 : Int) :=
  rowTotals 32768 458752 (-392558608) (-565744345) (-502406755) (-455347938) (-420531291) (-391696408) (-369256088) (-339725305) (-292895039) (-253351134) (-224890393) (-199160571) (-176638024) (-157612205) (-60674453) c14_0.down c14_1.down c14_2.down c14_3.down c14_4.down c14_5.down c14_6.down c14_7.down c14_8.down c14_9.down c14_10.down c14_11.down c14_12.down c14_13.down c14_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_0 : PLift (Gate 32768 491520 0 (-393066874)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_1 : PLift (Gate 32768 491520 1 (-567671111)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_2 : PLift (Gate 32768 491520 2 (-505503986)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_3 : PLift (Gate 32768 491520 3 (-457969537)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_4 : PLift (Gate 32768 491520 4 (-423776546)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_5 : PLift (Gate 32768 491520 5 (-396272481)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_6 : PLift (Gate 32768 491520 6 (-370588264)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_7 : PLift (Gate 32768 491520 7 (-320502701)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_8 : PLift (Gate 32768 491520 8 (-275558831)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_9 : PLift (Gate 32768 491520 9 (-237648550)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_10 : PLift (Gate 32768 491520 10 (-211190508)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_11 : PLift (Gate 32768 491520 11 (-186562261)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_12 : PLift (Gate 32768 491520 12 (-164653760)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_13 : PLift (Gate 32768 491520 13 (-147026830)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c15_14 : PLift (Gate 32768 491520 14 (-56453735)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s491520 : raw 32768 491520 = (-4714445975 : Int) :=
  rowTotals 32768 491520 (-393066874) (-567671111) (-505503986) (-457969537) (-423776546) (-396272481) (-370588264) (-320502701) (-275558831) (-237648550) (-211190508) (-186562261) (-164653760) (-147026830) (-56453735) c15_0.down c15_1.down c15_2.down c15_3.down c15_4.down c15_5.down c15_6.down c15_7.down c15_8.down c15_9.down c15_10.down c15_11.down c15_12.down c15_13.down c15_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_0 : PLift (Gate 32768 524288 0 (-393047722)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_1 : PLift (Gate 32768 524288 1 (-567737582)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_2 : PLift (Gate 32768 524288 2 (-505944326)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_3 : PLift (Gate 32768 524288 3 (-460003151)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_4 : PLift (Gate 32768 524288 4 (-426406927)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_5 : PLift (Gate 32768 524288 5 (-398638408)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_6 : PLift (Gate 32768 524288 6 (-362225291)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_7 : PLift (Gate 32768 524288 7 (-301585554)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_8 : PLift (Gate 32768 524288 8 (-258217930)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_9 : PLift (Gate 32768 524288 9 (-222639806)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_10 : PLift (Gate 32768 524288 10 (-197610699)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_11 : PLift (Gate 32768 524288 11 (-174182369)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_12 : PLift (Gate 32768 524288 12 (-153382866)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_13 : PLift (Gate 32768 524288 13 (-136635988)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c16_14 : PLift (Gate 32768 524288 14 (-52165664)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s524288 : raw 32768 524288 = (-4610424283 : Int) :=
  rowTotals 32768 524288 (-393047722) (-567737582) (-505944326) (-460003151) (-426406927) (-398638408) (-362225291) (-301585554) (-258217930) (-222639806) (-197610699) (-174182369) (-153382866) (-136635988) (-52165664) c16_0.down c16_1.down c16_2.down c16_3.down c16_4.down c16_5.down c16_6.down c16_7.down c16_8.down c16_9.down c16_10.down c16_11.down c16_12.down c16_13.down c16_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_0 : PLift (Gate 32768 557056 0 (-393030255)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_1 : PLift (Gate 32768 557056 1 (-568760821)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_2 : PLift (Gate 32768 557056 2 (-506845029)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_3 : PLift (Gate 32768 557056 3 (-460816082)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_4 : PLift (Gate 32768 557056 4 (-426391356)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_5 : PLift (Gate 32768 557056 5 (-399059238)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_6 : PLift (Gate 32768 557056 6 (-348133828)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_7 : PLift (Gate 32768 557056 7 (-284930594)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_8 : PLift (Gate 32768 557056 8 (-242487767)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_9 : PLift (Gate 32768 557056 9 (-209271656)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_10 : PLift (Gate 32768 557056 10 (-185422300)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_11 : PLift (Gate 32768 557056 11 (-162702440)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_12 : PLift (Gate 32768 557056 12 (-143384040)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_13 : PLift (Gate 32768 557056 13 (-126954707)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c17_14 : PLift (Gate 32768 557056 14 (-48557133)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s557056 : raw 32768 557056 = (-4506747246 : Int) :=
  rowTotals 32768 557056 (-393030255) (-568760821) (-506845029) (-460816082) (-426391356) (-399059238) (-348133828) (-284930594) (-242487767) (-209271656) (-185422300) (-162702440) (-143384040) (-126954707) (-48557133) c17_0.down c17_1.down c17_2.down c17_3.down c17_4.down c17_5.down c17_6.down c17_7.down c17_8.down c17_9.down c17_10.down c17_11.down c17_12.down c17_13.down c17_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_0 : PLift (Gate 32768 589824 0 (-392579607)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_1 : PLift (Gate 32768 589824 1 (-566153055)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_2 : PLift (Gate 32768 589824 2 (-504726954)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_3 : PLift (Gate 32768 589824 3 (-458879800)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_4 : PLift (Gate 32768 589824 4 (-424502681)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_5 : PLift (Gate 32768 589824 5 (-395137610)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_6 : PLift (Gate 32768 589824 6 (-328527773)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_7 : PLift (Gate 32768 589824 7 (-267803428)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_8 : PLift (Gate 32768 589824 8 (-226660778)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_9 : PLift (Gate 32768 589824 9 (-195502713)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_10 : PLift (Gate 32768 589824 10 (-172879928)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_11 : PLift (Gate 32768 589824 11 (-151513940)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_12 : PLift (Gate 32768 589824 12 (-132966675)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_13 : PLift (Gate 32768 589824 13 (-117678587)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c18_14 : PLift (Gate 32768 589824 14 (-45031980)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s589824 : raw 32768 589824 = (-4380545509 : Int) :=
  rowTotals 32768 589824 (-392579607) (-566153055) (-504726954) (-458879800) (-424502681) (-395137610) (-328527773) (-267803428) (-226660778) (-195502713) (-172879928) (-151513940) (-132966675) (-117678587) (-45031980) c18_0.down c18_1.down c18_2.down c18_3.down c18_4.down c18_5.down c18_6.down c18_7.down c18_8.down c18_9.down c18_10.down c18_11.down c18_12.down c18_13.down c18_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_0 : PLift (Gate 32768 622592 0 (-392985298)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_1 : PLift (Gate 32768 622592 1 (-567800330)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_2 : PLift (Gate 32768 622592 2 (-507028873)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_3 : PLift (Gate 32768 622592 3 (-461291913)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_4 : PLift (Gate 32768 622592 4 (-427772074)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_5 : PLift (Gate 32768 622592 5 (-392785944)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_6 : PLift (Gate 32768 622592 6 (-316801038)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_7 : PLift (Gate 32768 622592 7 (-256871439)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_8 : PLift (Gate 32768 622592 8 (-216631511)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_9 : PLift (Gate 32768 622592 9 (-186596184)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_10 : PLift (Gate 32768 622592 10 (-164275672)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_11 : PLift (Gate 32768 622592 11 (-144086529)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_12 : PLift (Gate 32768 622592 12 (-125861893)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_13 : PLift (Gate 32768 622592 13 (-111606623)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c19_14 : PLift (Gate 32768 622592 14 (-42571632)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s622592 : raw 32768 622592 = (-4314966953 : Int) :=
  rowTotals 32768 622592 (-392985298) (-567800330) (-507028873) (-461291913) (-427772074) (-392785944) (-316801038) (-256871439) (-216631511) (-186596184) (-164275672) (-144086529) (-125861893) (-111606623) (-42571632) c19_0.down c19_1.down c19_2.down c19_3.down c19_4.down c19_5.down c19_6.down c19_7.down c19_8.down c19_9.down c19_10.down c19_11.down c19_12.down c19_13.down c19_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_0 : PLift (Gate 32768 655360 0 (-393108162)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_1 : PLift (Gate 32768 655360 1 (-567976010)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_2 : PLift (Gate 32768 655360 2 (-506624066)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_3 : PLift (Gate 32768 655360 3 (-461238897)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_4 : PLift (Gate 32768 655360 4 (-427198619)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_5 : PLift (Gate 32768 655360 5 (-381181107)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_6 : PLift (Gate 32768 655360 6 (-300833731)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_7 : PLift (Gate 32768 655360 7 (-243434131)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_8 : PLift (Gate 32768 655360 8 (-204030816)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_9 : PLift (Gate 32768 655360 9 (-175331295)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_10 : PLift (Gate 32768 655360 10 (-154244924)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_11 : PLift (Gate 32768 655360 11 (-134793748)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_12 : PLift (Gate 32768 655360 12 (-117815547)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_13 : PLift (Gate 32768 655360 13 (-104228030)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c20_14 : PLift (Gate 32768 655360 14 (-39591938)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s655360 : raw 32768 655360 = (-4211631021 : Int) :=
  rowTotals 32768 655360 (-393108162) (-567976010) (-506624066) (-461238897) (-427198619) (-381181107) (-300833731) (-243434131) (-204030816) (-175331295) (-154244924) (-134793748) (-117815547) (-104228030) (-39591938) c20_0.down c20_1.down c20_2.down c20_3.down c20_4.down c20_5.down c20_6.down c20_7.down c20_8.down c20_9.down c20_10.down c20_11.down c20_12.down c20_13.down c20_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_0 : PLift (Gate 32768 688128 0 (-392583408)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_1 : PLift (Gate 32768 688128 1 (-566836104)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_2 : PLift (Gate 32768 688128 2 (-507379926)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_3 : PLift (Gate 32768 688128 3 (-462309631)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_4 : PLift (Gate 32768 688128 4 (-429414447)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_5 : PLift (Gate 32768 688128 5 (-371047808)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_6 : PLift (Gate 32768 688128 6 (-290403138)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_7 : PLift (Gate 32768 688128 7 (-234963544)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_8 : PLift (Gate 32768 688128 8 (-195953830)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_9 : PLift (Gate 32768 688128 9 (-167768938)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_10 : PLift (Gate 32768 688128 10 (-147775689)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_11 : PLift (Gate 32768 688128 11 (-128582328)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_12 : PLift (Gate 32768 688128 12 (-112555244)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_13 : PLift (Gate 32768 688128 13 (-99071322)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c21_14 : PLift (Gate 32768 688128 14 (-37444193)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s688128 : raw 32768 688128 = (-4144089550 : Int) :=
  rowTotals 32768 688128 (-392583408) (-566836104) (-507379926) (-462309631) (-429414447) (-371047808) (-290403138) (-234963544) (-195953830) (-167768938) (-147775689) (-128582328) (-112555244) (-99071322) (-37444193) c21_0.down c21_1.down c21_2.down c21_3.down c21_4.down c21_5.down c21_6.down c21_7.down c21_8.down c21_9.down c21_10.down c21_11.down c21_12.down c21_13.down c21_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_0 : PLift (Gate 32768 720896 0 (-393041049)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_1 : PLift (Gate 32768 720896 1 (-568589436)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_2 : PLift (Gate 32768 720896 2 (-508609939)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_3 : PLift (Gate 32768 720896 3 (-463929188)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_4 : PLift (Gate 32768 720896 4 (-430867768)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_5 : PLift (Gate 32768 720896 5 (-357791935)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_6 : PLift (Gate 32768 720896 6 (-279574053)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_7 : PLift (Gate 32768 720896 7 (-225698299)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_8 : PLift (Gate 32768 720896 8 (-187436482)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_9 : PLift (Gate 32768 720896 9 (-159963076)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_10 : PLift (Gate 32768 720896 10 (-140555775)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_11 : PLift (Gate 32768 720896 11 (-122261130)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_12 : PLift (Gate 32768 720896 12 (-106837777)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_13 : PLift (Gate 32768 720896 13 (-93512779)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c22_14 : PLift (Gate 32768 720896 14 (-35257152)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s720896 : raw 32768 720896 = (-4073925838 : Int) :=
  rowTotals 32768 720896 (-393041049) (-568589436) (-508609939) (-463929188) (-430867768) (-357791935) (-279574053) (-225698299) (-187436482) (-159963076) (-140555775) (-122261130) (-106837777) (-93512779) (-35257152) c22_0.down c22_1.down c22_2.down c22_3.down c22_4.down c22_5.down c22_6.down c22_7.down c22_8.down c22_9.down c22_10.down c22_11.down c22_12.down c22_13.down c22_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_0 : PLift (Gate 32768 753664 0 (-392555469)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_1 : PLift (Gate 32768 753664 1 (-567088282)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_2 : PLift (Gate 32768 753664 2 (-507699497)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_3 : PLift (Gate 32768 753664 3 (-462196645)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_4 : PLift (Gate 32768 753664 4 (-425252892)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_5 : PLift (Gate 32768 753664 5 (-340993786)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_6 : PLift (Gate 32768 753664 6 (-265641089)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_7 : PLift (Gate 32768 753664 7 (-214413881)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_8 : PLift (Gate 32768 753664 8 (-176863849)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_9 : PLift (Gate 32768 753664 9 (-150601297)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_10 : PLift (Gate 32768 753664 10 (-131769478)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_11 : PLift (Gate 32768 753664 11 (-114860053)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_12 : PLift (Gate 32768 753664 12 (-99918396)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_13 : PLift (Gate 32768 753664 13 (-87007984)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c23_14 : PLift (Gate 32768 753664 14 (-32714360)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s753664 : raw 32768 753664 = (-3969576958 : Int) :=
  rowTotals 32768 753664 (-392555469) (-567088282) (-507699497) (-462196645) (-425252892) (-340993786) (-265641089) (-214413881) (-176863849) (-150601297) (-131769478) (-114860053) (-99918396) (-87007984) (-32714360) c23_0.down c23_1.down c23_2.down c23_3.down c23_4.down c23_5.down c23_6.down c23_7.down c23_8.down c23_9.down c23_10.down c23_11.down c23_12.down c23_13.down c23_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_0 : PLift (Gate 32768 786432 0 (-392908694)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_1 : PLift (Gate 32768 786432 1 (-566994661)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_2 : PLift (Gate 32768 786432 2 (-507083977)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_3 : PLift (Gate 32768 786432 3 (-462855535)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_4 : PLift (Gate 32768 786432 4 (-420814078)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_5 : PLift (Gate 32768 786432 5 (-329474188)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_6 : PLift (Gate 32768 786432 6 (-257060353)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_7 : PLift (Gate 32768 786432 7 (-207674806)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_8 : PLift (Gate 32768 786432 8 (-170149663)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_9 : PLift (Gate 32768 786432 9 (-144398904)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_10 : PLift (Gate 32768 786432 10 (-126101394)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_11 : PLift (Gate 32768 786432 11 (-109902622)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_12 : PLift (Gate 32768 786432 12 (-95095063)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_13 : PLift (Gate 32768 786432 13 (-82573827)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c24_14 : PLift (Gate 32768 786432 14 (-31053990)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s786432 : raw 32768 786432 = (-3904141755 : Int) :=
  rowTotals 32768 786432 (-392908694) (-566994661) (-507083977) (-462855535) (-420814078) (-329474188) (-257060353) (-207674806) (-170149663) (-144398904) (-126101394) (-109902622) (-95095063) (-82573827) (-31053990) c24_0.down c24_1.down c24_2.down c24_3.down c24_4.down c24_5.down c24_6.down c24_7.down c24_8.down c24_9.down c24_10.down c24_11.down c24_12.down c24_13.down c24_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_0 : PLift (Gate 32768 819200 0 (-392736215)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_1 : PLift (Gate 32768 819200 1 (-567439677)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_2 : PLift (Gate 32768 819200 2 (-509204689)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_3 : PLift (Gate 32768 819200 3 (-464733024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_4 : PLift (Gate 32768 819200 4 (-414127431)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_5 : PLift (Gate 32768 819200 5 (-319128901)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_6 : PLift (Gate 32768 819200 6 (-248261371)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_7 : PLift (Gate 32768 819200 7 (-200736032)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_8 : PLift (Gate 32768 819200 8 (-164039600)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_9 : PLift (Gate 32768 819200 9 (-138298987)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_10 : PLift (Gate 32768 819200 10 (-120944555)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_11 : PLift (Gate 32768 819200 11 (-105098750)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_12 : PLift (Gate 32768 819200 12 (-90496134)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_13 : PLift (Gate 32768 819200 13 (-78425207)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c25_14 : PLift (Gate 32768 819200 14 (-29520335)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s819200 : raw 32768 819200 = (-3843190908 : Int) :=
  rowTotals 32768 819200 (-392736215) (-567439677) (-509204689) (-464733024) (-414127431) (-319128901) (-248261371) (-200736032) (-164039600) (-138298987) (-120944555) (-105098750) (-90496134) (-78425207) (-29520335) c25_0.down c25_1.down c25_2.down c25_3.down c25_4.down c25_5.down c25_6.down c25_7.down c25_8.down c25_9.down c25_10.down c25_11.down c25_12.down c25_13.down c25_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_0 : PLift (Gate 32768 851968 0 (-392830864)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_1 : PLift (Gate 32768 851968 1 (-566629522)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_2 : PLift (Gate 32768 851968 2 (-506344339)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_3 : PLift (Gate 32768 851968 3 (-462230909)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_4 : PLift (Gate 32768 851968 4 (-402631293)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_5 : PLift (Gate 32768 851968 5 (-305752407)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_6 : PLift (Gate 32768 851968 6 (-237464675)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_7 : PLift (Gate 32768 851968 7 (-192168937)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_8 : PLift (Gate 32768 851968 8 (-156285343)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_9 : PLift (Gate 32768 851968 9 (-131300061)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_10 : PLift (Gate 32768 851968 10 (-114998292)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_11 : PLift (Gate 32768 851968 11 (-99456857)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_12 : PLift (Gate 32768 851968 12 (-85329339)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_13 : PLift (Gate 32768 851968 13 (-73992082)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c26_14 : PLift (Gate 32768 851968 14 (-27643378)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s851968 : raw 32768 851968 = (-3755058298 : Int) :=
  rowTotals 32768 851968 (-392830864) (-566629522) (-506344339) (-462230909) (-402631293) (-305752407) (-237464675) (-192168937) (-156285343) (-131300061) (-114998292) (-99456857) (-85329339) (-73992082) (-27643378) c26_0.down c26_1.down c26_2.down c26_3.down c26_4.down c26_5.down c26_6.down c26_7.down c26_8.down c26_9.down c26_10.down c26_11.down c26_12.down c26_13.down c26_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_0 : PLift (Gate 32768 884736 0 (-392881180)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_1 : PLift (Gate 32768 884736 1 (-568785528)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_2 : PLift (Gate 32768 884736 2 (-511181184)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_3 : PLift (Gate 32768 884736 3 (-467010916)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_4 : PLift (Gate 32768 884736 4 (-395303359)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_5 : PLift (Gate 32768 884736 5 (-299016026)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_6 : PLift (Gate 32768 884736 6 (-232864735)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_7 : PLift (Gate 32768 884736 7 (-188550525)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_8 : PLift (Gate 32768 884736 8 (-153510201)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_9 : PLift (Gate 32768 884736 9 (-128073909)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_10 : PLift (Gate 32768 884736 10 (-112103053)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_11 : PLift (Gate 32768 884736 11 (-96530716)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_12 : PLift (Gate 32768 884736 12 (-82648146)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_13 : PLift (Gate 32768 884736 13 (-71463631)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c27_14 : PLift (Gate 32768 884736 14 (-26700857)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s884736 : raw 32768 884736 = (-3726623966 : Int) :=
  rowTotals 32768 884736 (-392881180) (-568785528) (-511181184) (-467010916) (-395303359) (-299016026) (-232864735) (-188550525) (-153510201) (-128073909) (-112103053) (-96530716) (-82648146) (-71463631) (-26700857) c27_0.down c27_1.down c27_2.down c27_3.down c27_4.down c27_5.down c27_6.down c27_7.down c27_8.down c27_9.down c27_10.down c27_11.down c27_12.down c27_13.down c27_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_0 : PLift (Gate 32768 917504 0 (-392995683)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_1 : PLift (Gate 32768 917504 1 (-567697730)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_2 : PLift (Gate 32768 917504 2 (-508799609)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_3 : PLift (Gate 32768 917504 3 (-465861108)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_4 : PLift (Gate 32768 917504 4 (-382862663)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_5 : PLift (Gate 32768 917504 5 (-288997571)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_6 : PLift (Gate 32768 917504 6 (-224872742)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_7 : PLift (Gate 32768 917504 7 (-181482893)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_8 : PLift (Gate 32768 917504 8 (-147633781)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_9 : PLift (Gate 32768 917504 9 (-122434740)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_10 : PLift (Gate 32768 917504 10 (-106869171)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_11 : PLift (Gate 32768 917504 11 (-91604971)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_12 : PLift (Gate 32768 917504 12 (-78444096)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_13 : PLift (Gate 32768 917504 13 (-67602799)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c28_14 : PLift (Gate 32768 917504 14 (-25239453)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s917504 : raw 32768 917504 = (-3653399010 : Int) :=
  rowTotals 32768 917504 (-392995683) (-567697730) (-508799609) (-465861108) (-382862663) (-288997571) (-224872742) (-181482893) (-147633781) (-122434740) (-106869171) (-91604971) (-78444096) (-67602799) (-25239453) c28_0.down c28_1.down c28_2.down c28_3.down c28_4.down c28_5.down c28_6.down c28_7.down c28_8.down c28_9.down c28_10.down c28_11.down c28_12.down c28_13.down c28_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_0 : PLift (Gate 32768 950272 0 (-392481922)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_1 : PLift (Gate 32768 950272 1 (-566912960)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_2 : PLift (Gate 32768 950272 2 (-509530322)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_3 : PLift (Gate 32768 950272 3 (-465002758)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_4 : PLift (Gate 32768 950272 4 (-370819249)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_5 : PLift (Gate 32768 950272 5 (-279518464)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_6 : PLift (Gate 32768 950272 6 (-217493303)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_7 : PLift (Gate 32768 950272 7 (-175304364)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_8 : PLift (Gate 32768 950272 8 (-142526533)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_9 : PLift (Gate 32768 950272 9 (-117943737)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_10 : PLift (Gate 32768 950272 10 (-102500378)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_11 : PLift (Gate 32768 950272 11 (-87652561)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_12 : PLift (Gate 32768 950272 12 (-74997705)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_13 : PLift (Gate 32768 950272 13 (-64394167)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c29_14 : PLift (Gate 32768 950272 14 (-23904683)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s950272 : raw 32768 950272 = (-3590983106 : Int) :=
  rowTotals 32768 950272 (-392481922) (-566912960) (-509530322) (-465002758) (-370819249) (-279518464) (-217493303) (-175304364) (-142526533) (-117943737) (-102500378) (-87652561) (-74997705) (-64394167) (-23904683) c29_0.down c29_1.down c29_2.down c29_3.down c29_4.down c29_5.down c29_6.down c29_7.down c29_8.down c29_9.down c29_10.down c29_11.down c29_12.down c29_13.down c29_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_0 : PLift (Gate 32768 983040 0 (-392850665)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_1 : PLift (Gate 32768 983040 1 (-567605757)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_2 : PLift (Gate 32768 983040 2 (-509493333)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_3 : PLift (Gate 32768 983040 3 (-463491057)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_4 : PLift (Gate 32768 983040 4 (-359621087)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_5 : PLift (Gate 32768 983040 5 (-270960781)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_6 : PLift (Gate 32768 983040 6 (-210514530)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_7 : PLift (Gate 32768 983040 7 (-169366400)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_8 : PLift (Gate 32768 983040 8 (-137687046)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_9 : PLift (Gate 32768 983040 9 (-113756619)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_10 : PLift (Gate 32768 983040 10 (-98378826)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_11 : PLift (Gate 32768 983040 11 (-83984942)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_12 : PLift (Gate 32768 983040 12 (-71664103)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_13 : PLift (Gate 32768 983040 13 (-61450164)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c30_14 : PLift (Gate 32768 983040 14 (-22735212)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s983040 : raw 32768 983040 = (-3533560522 : Int) :=
  rowTotals 32768 983040 (-392850665) (-567605757) (-509493333) (-463491057) (-359621087) (-270960781) (-210514530) (-169366400) (-137687046) (-113756619) (-98378826) (-83984942) (-71664103) (-61450164) (-22735212) c30_0.down c30_1.down c30_2.down c30_3.down c30_4.down c30_5.down c30_6.down c30_7.down c30_8.down c30_9.down c30_10.down c30_11.down c30_12.down c30_13.down c30_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_0 : PLift (Gate 32768 1015808 0 (-392826410)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_1 : PLift (Gate 32768 1015808 1 (-566249705)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_2 : PLift (Gate 32768 1015808 2 (-508401279)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_3 : PLift (Gate 32768 1015808 3 (-460451466)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_4 : PLift (Gate 32768 1015808 4 (-348896894)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_5 : PLift (Gate 32768 1015808 5 (-262528596)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_6 : PLift (Gate 32768 1015808 6 (-204167432)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_7 : PLift (Gate 32768 1015808 7 (-164117338)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_8 : PLift (Gate 32768 1015808 8 (-133177600)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_9 : PLift (Gate 32768 1015808 9 (-109285281)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_10 : PLift (Gate 32768 1015808 10 (-93893584)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_11 : PLift (Gate 32768 1015808 11 (-80159280)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_12 : PLift (Gate 32768 1015808 12 (-68231370)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_13 : PLift (Gate 32768 1015808 13 (-58253177)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c31_14 : PLift (Gate 32768 1015808 14 (-21522137)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1015808 : raw 32768 1015808 = (-3472161549 : Int) :=
  rowTotals 32768 1015808 (-392826410) (-566249705) (-508401279) (-460451466) (-348896894) (-262528596) (-204167432) (-164117338) (-133177600) (-109285281) (-93893584) (-80159280) (-68231370) (-58253177) (-21522137) c31_0.down c31_1.down c31_2.down c31_3.down c31_4.down c31_5.down c31_6.down c31_7.down c31_8.down c31_9.down c31_10.down c31_11.down c31_12.down c31_13.down c31_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_0 : PLift (Gate 65536 1048576 0 (-785247980)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_1 : PLift (Gate 65536 1048576 1 (-1134857488)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_2 : PLift (Gate 65536 1048576 2 (-1019708016)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_3 : PLift (Gate 65536 1048576 3 (-908164842)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_4 : PLift (Gate 65536 1048576 4 (-669883801)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_5 : PLift (Gate 65536 1048576 5 (-504244275)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_6 : PLift (Gate 65536 1048576 6 (-391786086)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_7 : PLift (Gate 65536 1048576 7 (-314805607)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_8 : PLift (Gate 65536 1048576 8 (-255858513)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_9 : PLift (Gate 65536 1048576 9 (-209215592)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_10 : PLift (Gate 65536 1048576 10 (-178277020)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_11 : PLift (Gate 65536 1048576 11 (-152021103)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_12 : PLift (Gate 65536 1048576 12 (-128923037)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_13 : PLift (Gate 65536 1048576 13 (-109342783)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c32_14 : PLift (Gate 65536 1048576 14 (-40104938)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1048576 : raw 65536 1048576 = (-6802441081 : Int) :=
  rowTotals 65536 1048576 (-785247980) (-1134857488) (-1019708016) (-908164842) (-669883801) (-504244275) (-391786086) (-314805607) (-255858513) (-209215592) (-178277020) (-152021103) (-128923037) (-109342783) (-40104938) c32_0.down c32_1.down c32_2.down c32_3.down c32_4.down c32_5.down c32_6.down c32_7.down c32_8.down c32_9.down c32_10.down c32_11.down c32_12.down c32_13.down c32_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_0 : PLift (Gate 65536 1114112 0 (-785055341)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_1 : PLift (Gate 65536 1114112 1 (-1132530817)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_2 : PLift (Gate 65536 1114112 2 (-1018179843)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_3 : PLift (Gate 65536 1114112 3 (-883738785)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_4 : PLift (Gate 65536 1114112 4 (-634823055)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_5 : PLift (Gate 65536 1114112 5 (-477642917)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_6 : PLift (Gate 65536 1114112 6 (-369773424)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_7 : PLift (Gate 65536 1114112 7 (-296253842)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_8 : PLift (Gate 65536 1114112 8 (-240917346)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_9 : PLift (Gate 65536 1114112 9 (-195593157)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_10 : PLift (Gate 65536 1114112 10 (-165257793)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_11 : PLift (Gate 65536 1114112 11 (-140366578)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_12 : PLift (Gate 65536 1114112 12 (-118314407)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_13 : PLift (Gate 65536 1114112 13 (-99506325)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c33_14 : PLift (Gate 65536 1114112 14 (-36243024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1114112 : raw 65536 1114112 = (-6594196654 : Int) :=
  rowTotals 65536 1114112 (-785055341) (-1132530817) (-1018179843) (-883738785) (-634823055) (-477642917) (-369773424) (-296253842) (-240917346) (-195593157) (-165257793) (-140366578) (-118314407) (-99506325) (-36243024) c33_0.down c33_1.down c33_2.down c33_3.down c33_4.down c33_5.down c33_6.down c33_7.down c33_8.down c33_9.down c33_10.down c33_11.down c33_12.down c33_13.down c33_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_0 : PLift (Gate 65536 1179648 0 (-785839897)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_1 : PLift (Gate 65536 1179648 1 (-1134277854)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_2 : PLift (Gate 65536 1179648 2 (-1019756469)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_3 : PLift (Gate 65536 1179648 3 (-854323262)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_4 : PLift (Gate 65536 1179648 4 (-603583081)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_5 : PLift (Gate 65536 1179648 5 (-453982723)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_6 : PLift (Gate 65536 1179648 6 (-351437933)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_7 : PLift (Gate 65536 1179648 7 (-281354788)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_8 : PLift (Gate 65536 1179648 8 (-228326371)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_9 : PLift (Gate 65536 1179648 9 (-184622337)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_10 : PLift (Gate 65536 1179648 10 (-154909956)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_11 : PLift (Gate 65536 1179648 11 (-130877856)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_12 : PLift (Gate 65536 1179648 12 (-109468943)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_13 : PLift (Gate 65536 1179648 13 (-91294753)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c34_14 : PLift (Gate 65536 1179648 14 (-32899329)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1179648 : raw 65536 1179648 = (-6416955552 : Int) :=
  rowTotals 65536 1179648 (-785839897) (-1134277854) (-1019756469) (-854323262) (-603583081) (-453982723) (-351437933) (-281354788) (-228326371) (-184622337) (-154909956) (-130877856) (-109468943) (-91294753) (-32899329) c34_0.down c34_1.down c34_2.down c34_3.down c34_4.down c34_5.down c34_6.down c34_7.down c34_8.down c34_9.down c34_10.down c34_11.down c34_12.down c34_13.down c34_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_0 : PLift (Gate 65536 1245184 0 (-785465525)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_1 : PLift (Gate 65536 1245184 1 (-1133580467)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_2 : PLift (Gate 65536 1245184 2 (-1021580694)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_3 : PLift (Gate 65536 1245184 3 (-822944891)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_4 : PLift (Gate 65536 1245184 4 (-576228335)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_5 : PLift (Gate 65536 1245184 5 (-433351190)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_6 : PLift (Gate 65536 1245184 6 (-335335190)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_7 : PLift (Gate 65536 1245184 7 (-268648841)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_8 : PLift (Gate 65536 1245184 8 (-216658585)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_9 : PLift (Gate 65536 1245184 9 (-174940257)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_10 : PLift (Gate 65536 1245184 10 (-145726547)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_11 : PLift (Gate 65536 1245184 11 (-122119556)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_12 : PLift (Gate 65536 1245184 12 (-101393658)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_13 : PLift (Gate 65536 1245184 13 (-83664356)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c35_14 : PLift (Gate 65536 1245184 14 (-30136322)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1245184 : raw 65536 1245184 = (-6251774414 : Int) :=
  rowTotals 65536 1245184 (-785465525) (-1133580467) (-1021580694) (-822944891) (-576228335) (-433351190) (-335335190) (-268648841) (-216658585) (-174940257) (-145726547) (-122119556) (-101393658) (-83664356) (-30136322) c35_0.down c35_1.down c35_2.down c35_3.down c35_4.down c35_5.down c35_6.down c35_7.down c35_8.down c35_9.down c35_10.down c35_11.down c35_12.down c35_13.down c35_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_0 : PLift (Gate 65536 1310720 0 (-785239115)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_1 : PLift (Gate 65536 1310720 1 (-1134189221)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_2 : PLift (Gate 65536 1310720 2 (-1020242929)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_3 : PLift (Gate 65536 1310720 3 (-786794973)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_4 : PLift (Gate 65536 1310720 4 (-549846832)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_5 : PLift (Gate 65536 1310720 5 (-413090379)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_6 : PLift (Gate 65536 1310720 6 (-318881834)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_7 : PLift (Gate 65536 1310720 7 (-255399074)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_8 : PLift (Gate 65536 1310720 8 (-205046825)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_9 : PLift (Gate 65536 1310720 9 (-165415842)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_10 : PLift (Gate 65536 1310720 10 (-137374265)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_11 : PLift (Gate 65536 1310720 11 (-113995263)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_12 : PLift (Gate 65536 1310720 12 (-93870947)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_13 : PLift (Gate 65536 1310720 13 (-76930086)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c36_14 : PLift (Gate 65536 1310720 14 (-27382601)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1310720 : raw 65536 1310720 = (-6083700186 : Int) :=
  rowTotals 65536 1310720 (-785239115) (-1134189221) (-1020242929) (-786794973) (-549846832) (-413090379) (-318881834) (-255399074) (-205046825) (-165415842) (-137374265) (-113995263) (-93870947) (-76930086) (-27382601) c36_0.down c36_1.down c36_2.down c36_3.down c36_4.down c36_5.down c36_6.down c36_7.down c36_8.down c36_9.down c36_10.down c36_11.down c36_12.down c36_13.down c36_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_0 : PLift (Gate 65536 1376256 0 (-785612532)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_1 : PLift (Gate 65536 1376256 1 (-1134185908)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_2 : PLift (Gate 65536 1376256 2 (-1017122478)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_3 : PLift (Gate 65536 1376256 3 (-755762128)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_4 : PLift (Gate 65536 1376256 4 (-528190276)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_5 : PLift (Gate 65536 1376256 5 (-396488371)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_6 : PLift (Gate 65536 1376256 6 (-305727610)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_7 : PLift (Gate 65536 1376256 7 (-244555930)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_8 : PLift (Gate 65536 1376256 8 (-195489282)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_9 : PLift (Gate 65536 1376256 9 (-157541107)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_10 : PLift (Gate 65536 1376256 10 (-130036162)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_11 : PLift (Gate 65536 1376256 11 (-106683286)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_12 : PLift (Gate 65536 1376256 12 (-87141918)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_13 : PLift (Gate 65536 1376256 13 (-70992816)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c37_14 : PLift (Gate 65536 1376256 14 (-25083131)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1376256 : raw 65536 1376256 = (-5940612935 : Int) :=
  rowTotals 65536 1376256 (-785612532) (-1134185908) (-1017122478) (-755762128) (-528190276) (-396488371) (-305727610) (-244555930) (-195489282) (-157541107) (-130036162) (-106683286) (-87141918) (-70992816) (-25083131) c37_0.down c37_1.down c37_2.down c37_3.down c37_4.down c37_5.down c37_6.down c37_7.down c37_8.down c37_9.down c37_10.down c37_11.down c37_12.down c37_13.down c37_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_0 : PLift (Gate 65536 1441792 0 (-785513264)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_1 : PLift (Gate 65536 1441792 1 (-1133649240)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_2 : PLift (Gate 65536 1441792 2 (-1006265825)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_3 : PLift (Gate 65536 1441792 3 (-723184038)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_4 : PLift (Gate 65536 1441792 4 (-505895129)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_5 : PLift (Gate 65536 1441792 5 (-379530768)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_6 : PLift (Gate 65536 1441792 6 (-292309766)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_7 : PLift (Gate 65536 1441792 7 (-233303578)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_8 : PLift (Gate 65536 1441792 8 (-186271912)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_9 : PLift (Gate 65536 1441792 9 (-149397415)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_10 : PLift (Gate 65536 1441792 10 (-122593720)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_11 : PLift (Gate 65536 1441792 11 (-99558399)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_12 : PLift (Gate 65536 1441792 12 (-80863063)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_13 : PLift (Gate 65536 1441792 13 (-65138357)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c38_14 : PLift (Gate 65536 1441792 14 (-22833128)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1441792 : raw 65536 1441792 = (-5786307602 : Int) :=
  rowTotals 65536 1441792 (-785513264) (-1133649240) (-1006265825) (-723184038) (-505895129) (-379530768) (-292309766) (-233303578) (-186271912) (-149397415) (-122593720) (-99558399) (-80863063) (-65138357) (-22833128) c38_0.down c38_1.down c38_2.down c38_3.down c38_4.down c38_5.down c38_6.down c38_7.down c38_8.down c38_9.down c38_10.down c38_11.down c38_12.down c38_13.down c38_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_0 : PLift (Gate 65536 1507328 0 (-785173363)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_1 : PLift (Gate 65536 1507328 1 (-1131947262)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_2 : PLift (Gate 65536 1507328 2 (-994194807)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_3 : PLift (Gate 65536 1507328 3 (-693937994)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_4 : PLift (Gate 65536 1507328 4 (-484710591)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_5 : PLift (Gate 65536 1507328 5 (-362591253)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_6 : PLift (Gate 65536 1507328 6 (-279403485)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_7 : PLift (Gate 65536 1507328 7 (-222255012)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_8 : PLift (Gate 65536 1507328 8 (-177449194)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_9 : PLift (Gate 65536 1507328 9 (-142034655)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_10 : PLift (Gate 65536 1507328 10 (-115952987)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_11 : PLift (Gate 65536 1507328 11 (-93095450)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_12 : PLift (Gate 65536 1507328 12 (-75075187)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_13 : PLift (Gate 65536 1507328 13 (-59968077)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c39_14 : PLift (Gate 65536 1507328 14 (-20828409)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1507328 : raw 65536 1507328 = (-5638617726 : Int) :=
  rowTotals 65536 1507328 (-785173363) (-1131947262) (-994194807) (-693937994) (-484710591) (-362591253) (-279403485) (-222255012) (-177449194) (-142034655) (-115952987) (-93095450) (-75075187) (-59968077) (-20828409) c39_0.down c39_1.down c39_2.down c39_3.down c39_4.down c39_5.down c39_6.down c39_7.down c39_8.down c39_9.down c39_10.down c39_11.down c39_12.down c39_13.down c39_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_0 : PLift (Gate 65536 1572864 0 (-785745090)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_1 : PLift (Gate 65536 1572864 1 (-1134708765)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_2 : PLift (Gate 65536 1572864 2 (-985510619)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_3 : PLift (Gate 65536 1572864 3 (-672395788)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_4 : PLift (Gate 65536 1572864 4 (-469794742)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_5 : PLift (Gate 65536 1572864 5 (-351540663)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_6 : PLift (Gate 65536 1572864 6 (-270823290)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_7 : PLift (Gate 65536 1572864 7 (-214593710)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_8 : PLift (Gate 65536 1572864 8 (-171400752)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_9 : PLift (Gate 65536 1572864 9 (-136921351)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_10 : PLift (Gate 65536 1572864 10 (-111347449)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_11 : PLift (Gate 65536 1572864 11 (-88669685)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_12 : PLift (Gate 65536 1572864 12 (-70819497)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_13 : PLift (Gate 65536 1572864 13 (-56029543)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c40_14 : PLift (Gate 65536 1572864 14 (-19200804)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1572864 : raw 65536 1572864 = (-5539501748 : Int) :=
  rowTotals 65536 1572864 (-785745090) (-1134708765) (-985510619) (-672395788) (-469794742) (-351540663) (-270823290) (-214593710) (-171400752) (-136921351) (-111347449) (-88669685) (-70819497) (-56029543) (-19200804) c40_0.down c40_1.down c40_2.down c40_3.down c40_4.down c40_5.down c40_6.down c40_7.down c40_8.down c40_9.down c40_10.down c40_11.down c40_12.down c40_13.down c40_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_0 : PLift (Gate 65536 1638400 0 (-785339141)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_1 : PLift (Gate 65536 1638400 1 (-1132164541)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_2 : PLift (Gate 65536 1638400 2 (-965816191)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_3 : PLift (Gate 65536 1638400 3 (-644212033)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_4 : PLift (Gate 65536 1638400 4 (-449785071)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_5 : PLift (Gate 65536 1638400 5 (-336162209)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_6 : PLift (Gate 65536 1638400 6 (-258818771)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_7 : PLift (Gate 65536 1638400 7 (-204398693)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_8 : PLift (Gate 65536 1638400 8 (-162898847)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_9 : PLift (Gate 65536 1638400 9 (-129382142)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_10 : PLift (Gate 65536 1638400 10 (-104556505)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_11 : PLift (Gate 65536 1638400 11 (-82751763)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_12 : PLift (Gate 65536 1638400 12 (-65414504)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_13 : PLift (Gate 65536 1638400 13 (-51145891)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c41_14 : PLift (Gate 65536 1638400 14 (-17243966)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1638400 : raw 65536 1638400 = (-5390090268 : Int) :=
  rowTotals 65536 1638400 (-785339141) (-1132164541) (-965816191) (-644212033) (-449785071) (-336162209) (-258818771) (-204398693) (-162898847) (-129382142) (-104556505) (-82751763) (-65414504) (-51145891) (-17243966) c41_0.down c41_1.down c41_2.down c41_3.down c41_4.down c41_5.down c41_6.down c41_7.down c41_8.down c41_9.down c41_10.down c41_11.down c41_12.down c41_13.down c41_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_0 : PLift (Gate 65536 1703936 0 (-785224041)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_1 : PLift (Gate 65536 1703936 1 (-1131671220)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_2 : PLift (Gate 65536 1703936 2 (-947905137)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_3 : PLift (Gate 65536 1703936 3 (-620798171)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_4 : PLift (Gate 65536 1703936 4 (-432909856)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_5 : PLift (Gate 65536 1703936 5 (-323325816)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_6 : PLift (Gate 65536 1703936 6 (-248163230)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_7 : PLift (Gate 65536 1703936 7 (-195547991)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_8 : PLift (Gate 65536 1703936 8 (-155593411)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_9 : PLift (Gate 65536 1703936 9 (-122846267)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_10 : PLift (Gate 65536 1703936 10 (-98702254)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_11 : PLift (Gate 65536 1703936 11 (-77743498)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_12 : PLift (Gate 65536 1703936 12 (-60775514)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_13 : PLift (Gate 65536 1703936 13 (-46762573)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c42_14 : PLift (Gate 65536 1703936 14 (-15560780)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1703936 : raw 65536 1703936 = (-5263529759 : Int) :=
  rowTotals 65536 1703936 (-785224041) (-1131671220) (-947905137) (-620798171) (-432909856) (-323325816) (-248163230) (-195547991) (-155593411) (-122846267) (-98702254) (-77743498) (-60775514) (-46762573) (-15560780) c42_0.down c42_1.down c42_2.down c42_3.down c42_4.down c42_5.down c42_6.down c42_7.down c42_8.down c42_9.down c42_10.down c42_11.down c42_12.down c42_13.down c42_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_0 : PLift (Gate 65536 1769472 0 (-785280214)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_1 : PLift (Gate 65536 1769472 1 (-1131481435)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_2 : PLift (Gate 65536 1769472 2 (-932174945)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_3 : PLift (Gate 65536 1769472 3 (-602583807)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_4 : PLift (Gate 65536 1769472 4 (-420501060)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_5 : PLift (Gate 65536 1769472 5 (-313716963)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_6 : PLift (Gate 65536 1769472 6 (-240402214)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_7 : PLift (Gate 65536 1769472 7 (-189402371)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_8 : PLift (Gate 65536 1769472 8 (-150626775)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_9 : PLift (Gate 65536 1769472 9 (-118616154)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_10 : PLift (Gate 65536 1769472 10 (-95055781)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_11 : PLift (Gate 65536 1769472 11 (-74359489)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_12 : PLift (Gate 65536 1769472 12 (-57423050)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_13 : PLift (Gate 65536 1769472 13 (-43518780)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c43_14 : PLift (Gate 65536 1769472 14 (-14214562)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1769472 : raw 65536 1769472 = (-5169357600 : Int) :=
  rowTotals 65536 1769472 (-785280214) (-1131481435) (-932174945) (-602583807) (-420501060) (-313716963) (-240402214) (-189402371) (-150626775) (-118616154) (-95055781) (-74359489) (-57423050) (-43518780) (-14214562) c43_0.down c43_1.down c43_2.down c43_3.down c43_4.down c43_5.down c43_6.down c43_7.down c43_8.down c43_9.down c43_10.down c43_11.down c43_12.down c43_13.down c43_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_0 : PLift (Gate 65536 1835008 0 (-785523455)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_1 : PLift (Gate 65536 1835008 1 (-1132611414)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_2 : PLift (Gate 65536 1835008 2 (-913874122)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_3 : PLift (Gate 65536 1835008 3 (-583943199)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_4 : PLift (Gate 65536 1835008 4 (-406736614)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_5 : PLift (Gate 65536 1835008 5 (-303549692)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_6 : PLift (Gate 65536 1835008 6 (-232140303)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_7 : PLift (Gate 65536 1835008 7 (-182968068)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_8 : PLift (Gate 65536 1835008 8 (-144760887)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_9 : PLift (Gate 65536 1835008 9 (-113517479)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_10 : PLift (Gate 65536 1835008 10 (-90870372)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_11 : PLift (Gate 65536 1835008 11 (-70705973)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_12 : PLift (Gate 65536 1835008 12 (-53716548)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_13 : PLift (Gate 65536 1835008 13 (-39978468)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c44_14 : PLift (Gate 65536 1835008 14 (-12695885)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1835008 : raw 65536 1835008 = (-5067592479 : Int) :=
  rowTotals 65536 1835008 (-785523455) (-1132611414) (-913874122) (-583943199) (-406736614) (-303549692) (-232140303) (-182968068) (-144760887) (-113517479) (-90870372) (-70705973) (-53716548) (-39978468) (-12695885) c44_0.down c44_1.down c44_2.down c44_3.down c44_4.down c44_5.down c44_6.down c44_7.down c44_8.down c44_9.down c44_10.down c44_11.down c44_12.down c44_13.down c44_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_0 : PLift (Gate 65536 1900544 0 (-785499913)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_1 : PLift (Gate 65536 1900544 1 (-1134327241)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_2 : PLift (Gate 65536 1900544 2 (-893296803)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_3 : PLift (Gate 65536 1900544 3 (-567228387)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_4 : PLift (Gate 65536 1900544 4 (-394895917)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_5 : PLift (Gate 65536 1900544 5 (-294940201)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_6 : PLift (Gate 65536 1900544 6 (-224980453)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_7 : PLift (Gate 65536 1900544 7 (-177110285)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_8 : PLift (Gate 65536 1900544 8 (-139669594)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_9 : PLift (Gate 65536 1900544 9 (-108938415)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_10 : PLift (Gate 65536 1900544 10 (-86906160)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_11 : PLift (Gate 65536 1900544 11 (-67190526)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_12 : PLift (Gate 65536 1900544 12 (-50349521)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_13 : PLift (Gate 65536 1900544 13 (-36656630)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c45_14 : PLift (Gate 65536 1900544 14 (-11466761)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1900544 : raw 65536 1900544 = (-4973456807 : Int) :=
  rowTotals 65536 1900544 (-785499913) (-1134327241) (-893296803) (-567228387) (-394895917) (-294940201) (-224980453) (-177110285) (-139669594) (-108938415) (-86906160) (-67190526) (-50349521) (-36656630) (-11466761) c45_0.down c45_1.down c45_2.down c45_3.down c45_4.down c45_5.down c45_6.down c45_7.down c45_8.down c45_9.down c45_10.down c45_11.down c45_12.down c45_13.down c45_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_0 : PLift (Gate 65536 1966080 0 (-785331733)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_1 : PLift (Gate 65536 1966080 1 (-1131888393)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_2 : PLift (Gate 65536 1966080 2 (-870023259)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_3 : PLift (Gate 65536 1966080 3 (-548157913)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_4 : PLift (Gate 65536 1966080 4 (-380971408)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_5 : PLift (Gate 65536 1966080 5 (-284270833)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_6 : PLift (Gate 65536 1966080 6 (-216394040)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_7 : PLift (Gate 65536 1966080 7 (-170206101)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_8 : PLift (Gate 65536 1966080 8 (-133778581)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_9 : PLift (Gate 65536 1966080 9 (-104281994)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_10 : PLift (Gate 65536 1966080 10 (-82582034)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_11 : PLift (Gate 65536 1966080 11 (-63514183)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_12 : PLift (Gate 65536 1966080 12 (-46844889)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_13 : PLift (Gate 65536 1966080 13 (-33242282)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c46_14 : PLift (Gate 65536 1966080 14 (-10143178)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s1966080 : raw 65536 1966080 = (-4861630821 : Int) :=
  rowTotals 65536 1966080 (-785331733) (-1131888393) (-870023259) (-548157913) (-380971408) (-284270833) (-216394040) (-170206101) (-133778581) (-104281994) (-82582034) (-63514183) (-46844889) (-33242282) (-10143178) c46_0.down c46_1.down c46_2.down c46_3.down c46_4.down c46_5.down c46_6.down c46_7.down c46_8.down c46_9.down c46_10.down c46_11.down c46_12.down c46_13.down c46_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_0 : PLift (Gate 65536 2031616 0 (-785632353)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_1 : PLift (Gate 65536 2031616 1 (-1133090794)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_2 : PLift (Gate 65536 2031616 2 (-847997070)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_3 : PLift (Gate 65536 2031616 3 (-532359160)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_4 : PLift (Gate 65536 2031616 4 (-369934395)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_5 : PLift (Gate 65536 2031616 5 (-275661040)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_6 : PLift (Gate 65536 2031616 6 (-209278251)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_7 : PLift (Gate 65536 2031616 7 (-164542034)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_8 : PLift (Gate 65536 2031616 8 (-128618803)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_9 : PLift (Gate 65536 2031616 9 (-99967850)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_10 : PLift (Gate 65536 2031616 10 (-78926301)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_11 : PLift (Gate 65536 2031616 11 (-60218422)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_12 : PLift (Gate 65536 2031616 12 (-43809756)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_13 : PLift (Gate 65536 2031616 13 (-30297249)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c47_14 : PLift (Gate 65536 2031616 14 (-9081319)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2031616 : raw 65536 2031616 = (-4769414797 : Int) :=
  rowTotals 65536 2031616 (-785632353) (-1133090794) (-847997070) (-532359160) (-369934395) (-275661040) (-209278251) (-164542034) (-128618803) (-99967850) (-78926301) (-60218422) (-43809756) (-30297249) (-9081319) c47_0.down c47_1.down c47_2.down c47_3.down c47_4.down c47_5.down c47_6.down c47_7.down c47_8.down c47_9.down c47_10.down c47_11.down c47_12.down c47_13.down c47_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_0 : PLift (Gate 65536 2097152 0 (-785618203)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_1 : PLift (Gate 65536 2097152 1 (-1130389824)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_2 : PLift (Gate 65536 2097152 2 (-825277484)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_3 : PLift (Gate 65536 2097152 3 (-516825311)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_4 : PLift (Gate 65536 2097152 4 (-358510153)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_5 : PLift (Gate 65536 2097152 5 (-266706524)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_6 : PLift (Gate 65536 2097152 6 (-202588505)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_7 : PLift (Gate 65536 2097152 7 (-158859603)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_8 : PLift (Gate 65536 2097152 8 (-123747214)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_9 : PLift (Gate 65536 2097152 9 (-95836047)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_10 : PLift (Gate 65536 2097152 10 (-75270183)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_11 : PLift (Gate 65536 2097152 11 (-56891802)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_12 : PLift (Gate 65536 2097152 12 (-40589615)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_13 : PLift (Gate 65536 2097152 13 (-27483503)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c48_14 : PLift (Gate 65536 2097152 14 (-8143641)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2097152 : raw 65536 2097152 = (-4672737612 : Int) :=
  rowTotals 65536 2097152 (-785618203) (-1130389824) (-825277484) (-516825311) (-358510153) (-266706524) (-202588505) (-158859603) (-123747214) (-95836047) (-75270183) (-56891802) (-40589615) (-27483503) (-8143641) c48_0.down c48_1.down c48_2.down c48_3.down c48_4.down c48_5.down c48_6.down c48_7.down c48_8.down c48_9.down c48_10.down c48_11.down c48_12.down c48_13.down c48_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_0 : PLift (Gate 65536 2162688 0 (-785311185)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_1 : PLift (Gate 65536 2162688 1 (-1130804884)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_2 : PLift (Gate 65536 2162688 2 (-804781442)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_3 : PLift (Gate 65536 2162688 3 (-504590013)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_4 : PLift (Gate 65536 2162688 4 (-350395415)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_5 : PLift (Gate 65536 2162688 5 (-260507763)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_6 : PLift (Gate 65536 2162688 6 (-197835523)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_7 : PLift (Gate 65536 2162688 7 (-154656597)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_8 : PLift (Gate 65536 2162688 8 (-120073916)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_9 : PLift (Gate 65536 2162688 9 (-92775467)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_10 : PLift (Gate 65536 2162688 10 (-72748717)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_11 : PLift (Gate 65536 2162688 11 (-54422233)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_12 : PLift (Gate 65536 2162688 12 (-38270365)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_13 : PLift (Gate 65536 2162688 13 (-25405457)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c49_14 : PLift (Gate 65536 2162688 14 (-7326868)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2162688 : raw 65536 2162688 = (-4599905845 : Int) :=
  rowTotals 65536 2162688 (-785311185) (-1130804884) (-804781442) (-504590013) (-350395415) (-260507763) (-197835523) (-154656597) (-120073916) (-92775467) (-72748717) (-54422233) (-38270365) (-25405457) (-7326868) c49_0.down c49_1.down c49_2.down c49_3.down c49_4.down c49_5.down c49_6.down c49_7.down c49_8.down c49_9.down c49_10.down c49_11.down c49_12.down c49_13.down c49_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_0 : PLift (Gate 65536 2228224 0 (-785188261)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_1 : PLift (Gate 65536 2228224 1 (-1126534349)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_2 : PLift (Gate 65536 2228224 2 (-781386125)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_3 : PLift (Gate 65536 2228224 3 (-489321557)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_4 : PLift (Gate 65536 2228224 4 (-339485005)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_5 : PLift (Gate 65536 2228224 5 (-251864342)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_6 : PLift (Gate 65536 2228224 6 (-191041651)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_7 : PLift (Gate 65536 2228224 7 (-149160993)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_8 : PLift (Gate 65536 2228224 8 (-115659260)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_9 : PLift (Gate 65536 2228224 9 (-88979704)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_10 : PLift (Gate 65536 2228224 10 (-69536154)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_11 : PLift (Gate 65536 2228224 11 (-51390305)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_12 : PLift (Gate 65536 2228224 12 (-35489306)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_13 : PLift (Gate 65536 2228224 13 (-23140199)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c50_14 : PLift (Gate 65536 2228224 14 (-6430524)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2228224 : raw 65536 2228224 = (-4504607735 : Int) :=
  rowTotals 65536 2228224 (-785188261) (-1126534349) (-781386125) (-489321557) (-339485005) (-251864342) (-191041651) (-149160993) (-115659260) (-88979704) (-69536154) (-51390305) (-35489306) (-23140199) (-6430524) c50_0.down c50_1.down c50_2.down c50_3.down c50_4.down c50_5.down c50_6.down c50_7.down c50_8.down c50_9.down c50_10.down c50_11.down c50_12.down c50_13.down c50_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_0 : PLift (Gate 65536 2293760 0 (-785923487)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_1 : PLift (Gate 65536 2293760 1 (-1126734717)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_2 : PLift (Gate 65536 2293760 2 (-763111906)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_3 : PLift (Gate 65536 2293760 3 (-477436316)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_4 : PLift (Gate 65536 2293760 4 (-331230669)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_5 : PLift (Gate 65536 2293760 5 (-245016753)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_6 : PLift (Gate 65536 2293760 6 (-185574767)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_7 : PLift (Gate 65536 2293760 7 (-144483114)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_8 : PLift (Gate 65536 2293760 8 (-111591271)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_9 : PLift (Gate 65536 2293760 9 (-85537307)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_10 : PLift (Gate 65536 2293760 10 (-66380024)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_11 : PLift (Gate 65536 2293760 11 (-48546451)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_12 : PLift (Gate 65536 2293760 12 (-33189362)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_13 : PLift (Gate 65536 2293760 13 (-21193959)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c51_14 : PLift (Gate 65536 2293760 14 (-5572151)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2293760 : raw 65536 2293760 = (-4431522254 : Int) :=
  rowTotals 65536 2293760 (-785923487) (-1126734717) (-763111906) (-477436316) (-331230669) (-245016753) (-185574767) (-144483114) (-111591271) (-85537307) (-66380024) (-48546451) (-33189362) (-21193959) (-5572151) c51_0.down c51_1.down c51_2.down c51_3.down c51_4.down c51_5.down c51_6.down c51_7.down c51_8.down c51_9.down c51_10.down c51_11.down c51_12.down c51_13.down c51_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_0 : PLift (Gate 65536 2359296 0 (-784929262)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_1 : PLift (Gate 65536 2359296 1 (-1119887441)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_2 : PLift (Gate 65536 2359296 2 (-742946736)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_3 : PLift (Gate 65536 2359296 3 (-464705185)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_4 : PLift (Gate 65536 2359296 4 (-322607379)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_5 : PLift (Gate 65536 2359296 5 (-238722188)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_6 : PLift (Gate 65536 2359296 6 (-180636905)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_7 : PLift (Gate 65536 2359296 7 (-140133873)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_8 : PLift (Gate 65536 2359296 8 (-108250909)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_9 : PLift (Gate 65536 2359296 9 (-82652224)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_10 : PLift (Gate 65536 2359296 10 (-63624611)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_11 : PLift (Gate 65536 2359296 11 (-45996311)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_12 : PLift (Gate 65536 2359296 12 (-31000853)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_13 : PLift (Gate 65536 2359296 13 (-19177908)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c52_14 : PLift (Gate 65536 2359296 14 (-4637189)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2359296 : raw 65536 2359296 = (-4349908974 : Int) :=
  rowTotals 65536 2359296 (-784929262) (-1119887441) (-742946736) (-464705185) (-322607379) (-238722188) (-180636905) (-140133873) (-108250909) (-82652224) (-63624611) (-45996311) (-31000853) (-19177908) (-4637189) c52_0.down c52_1.down c52_2.down c52_3.down c52_4.down c52_5.down c52_6.down c52_7.down c52_8.down c52_9.down c52_10.down c52_11.down c52_12.down c52_13.down c52_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_0 : PLift (Gate 65536 2424832 0 (-785657090)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_1 : PLift (Gate 65536 2424832 1 (-1120529955)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_2 : PLift (Gate 65536 2424832 2 (-728152057)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_3 : PLift (Gate 65536 2424832 3 (-455593402)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_4 : PLift (Gate 65536 2424832 4 (-315617847)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_5 : PLift (Gate 65536 2424832 5 (-232722979)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_6 : PLift (Gate 65536 2424832 6 (-176407766)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_7 : PLift (Gate 65536 2424832 7 (-136535699)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_8 : PLift (Gate 65536 2424832 8 (-105292623)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_9 : PLift (Gate 65536 2424832 9 (-80159345)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_10 : PLift (Gate 65536 2424832 10 (-61287140)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_11 : PLift (Gate 65536 2424832 11 (-43806195)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_12 : PLift (Gate 65536 2424832 12 (-29365661)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_13 : PLift (Gate 65536 2424832 13 (-17436641)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c53_14 : PLift (Gate 65536 2424832 14 (-3650742)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2424832 : raw 65536 2424832 = (-4292215142 : Int) :=
  rowTotals 65536 2424832 (-785657090) (-1120529955) (-728152057) (-455593402) (-315617847) (-232722979) (-176407766) (-136535699) (-105292623) (-80159345) (-61287140) (-43806195) (-29365661) (-17436641) (-3650742) c53_0.down c53_1.down c53_2.down c53_3.down c53_4.down c53_5.down c53_6.down c53_7.down c53_8.down c53_9.down c53_10.down c53_11.down c53_12.down c53_13.down c53_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_0 : PLift (Gate 65536 2490368 0 (-785583946)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_1 : PLift (Gate 65536 2490368 1 (-1112504158)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_2 : PLift (Gate 65536 2490368 2 (-706666938)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_3 : PLift (Gate 65536 2490368 3 (-442006278)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_4 : PLift (Gate 65536 2490368 4 (-306922233)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_5 : PLift (Gate 65536 2490368 5 (-226219699)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_6 : PLift (Gate 65536 2490368 6 (-170698572)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_7 : PLift (Gate 65536 2490368 7 (-131632015)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_8 : PLift (Gate 65536 2490368 8 (-101168710)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_9 : PLift (Gate 65536 2490368 9 (-76654149)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_10 : PLift (Gate 65536 2490368 10 (-58112445)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_11 : PLift (Gate 65536 2490368 11 (-41088452)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_12 : PLift (Gate 65536 2490368 12 (-27176512)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_13 : PLift (Gate 65536 2490368 13 (-15156578)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c54_14 : PLift (Gate 65536 2490368 14 (-2880490)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2490368 : raw 65536 2490368 = (-4204471175 : Int) :=
  rowTotals 65536 2490368 (-785583946) (-1112504158) (-706666938) (-442006278) (-306922233) (-226219699) (-170698572) (-131632015) (-101168710) (-76654149) (-58112445) (-41088452) (-27176512) (-15156578) (-2880490) c54_0.down c54_1.down c54_2.down c54_3.down c54_4.down c54_5.down c54_6.down c54_7.down c54_8.down c54_9.down c54_10.down c54_11.down c54_12.down c54_13.down c54_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_0 : PLift (Gate 65536 2555904 0 (-785480554)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_1 : PLift (Gate 65536 2555904 1 (-1106439128)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_2 : PLift (Gate 65536 2555904 2 (-692385899)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_3 : PLift (Gate 65536 2555904 3 (-432371720)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_4 : PLift (Gate 65536 2555904 4 (-299784164)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_5 : PLift (Gate 65536 2555904 5 (-220883864)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_6 : PLift (Gate 65536 2555904 6 (-166298399)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_7 : PLift (Gate 65536 2555904 7 (-127986663)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_8 : PLift (Gate 65536 2555904 8 (-98174988)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_9 : PLift (Gate 65536 2555904 9 (-74019338)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_10 : PLift (Gate 65536 2555904 10 (-55528278)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_11 : PLift (Gate 65536 2555904 11 (-38982085)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_12 : PLift (Gate 65536 2555904 12 (-25421940)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_13 : PLift (Gate 65536 2555904 13 (-13270061)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c55_14 : PLift (Gate 65536 2555904 14 (-2295940)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2555904 : raw 65536 2555904 = (-4139323021 : Int) :=
  rowTotals 65536 2555904 (-785480554) (-1106439128) (-692385899) (-432371720) (-299784164) (-220883864) (-166298399) (-127986663) (-98174988) (-74019338) (-55528278) (-38982085) (-25421940) (-13270061) (-2295940) c55_0.down c55_1.down c55_2.down c55_3.down c55_4.down c55_5.down c55_6.down c55_7.down c55_8.down c55_9.down c55_10.down c55_11.down c55_12.down c55_13.down c55_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_0 : PLift (Gate 65536 2621440 0 (-785072998)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_1 : PLift (Gate 65536 2621440 1 (-1098597073)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_2 : PLift (Gate 65536 2621440 2 (-675938196)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_3 : PLift (Gate 65536 2621440 3 (-421804992)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_4 : PLift (Gate 65536 2621440 4 (-291921508)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_5 : PLift (Gate 65536 2621440 5 (-214967008)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_6 : PLift (Gate 65536 2621440 6 (-161901252)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_7 : PLift (Gate 65536 2621440 7 (-124323369)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_8 : PLift (Gate 65536 2621440 8 (-95285606)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_9 : PLift (Gate 65536 2621440 9 (-71467481)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_10 : PLift (Gate 65536 2621440 10 (-53169020)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_11 : PLift (Gate 65536 2621440 11 (-37074455)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_12 : PLift (Gate 65536 2621440 12 (-23705757)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_13 : PLift (Gate 65536 2621440 13 (-11404177)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c56_14 : PLift (Gate 65536 2621440 14 (-1783597)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2621440 : raw 65536 2621440 = (-4068416489 : Int) :=
  rowTotals 65536 2621440 (-785072998) (-1098597073) (-675938196) (-421804992) (-291921508) (-214967008) (-161901252) (-124323369) (-95285606) (-71467481) (-53169020) (-37074455) (-23705757) (-11404177) (-1783597) c56_0.down c56_1.down c56_2.down c56_3.down c56_4.down c56_5.down c56_6.down c56_7.down c56_8.down c56_9.down c56_10.down c56_11.down c56_12.down c56_13.down c56_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_0 : PLift (Gate 65536 2686976 0 (-785493922)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_1 : PLift (Gate 65536 2686976 1 (-1092370806)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_2 : PLift (Gate 65536 2686976 2 (-661444893)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_3 : PLift (Gate 65536 2686976 3 (-412517785)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_4 : PLift (Gate 65536 2686976 4 (-285542597)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_5 : PLift (Gate 65536 2686976 5 (-210208158)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_6 : PLift (Gate 65536 2686976 6 (-157934193)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_7 : PLift (Gate 65536 2686976 7 (-120974371)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_8 : PLift (Gate 65536 2686976 8 (-92518213)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_9 : PLift (Gate 65536 2686976 9 (-68983270)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_10 : PLift (Gate 65536 2686976 10 (-50813968)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_11 : PLift (Gate 65536 2686976 11 (-35265714)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_12 : PLift (Gate 65536 2686976 12 (-21859000)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_13 : PLift (Gate 65536 2686976 13 (-9844236)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c57_14 : PLift (Gate 65536 2686976 14 (-1133144)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2686976 : raw 65536 2686976 = (-4006904270 : Int) :=
  rowTotals 65536 2686976 (-785493922) (-1092370806) (-661444893) (-412517785) (-285542597) (-210208158) (-157934193) (-120974371) (-92518213) (-68983270) (-50813968) (-35265714) (-21859000) (-9844236) (-1133144) c57_0.down c57_1.down c57_2.down c57_3.down c57_4.down c57_5.down c57_6.down c57_7.down c57_8.down c57_9.down c57_10.down c57_11.down c57_12.down c57_13.down c57_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_0 : PLift (Gate 65536 2752512 0 (-785429986)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_1 : PLift (Gate 65536 2752512 1 (-1084125725)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_2 : PLift (Gate 65536 2752512 2 (-646669149)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_3 : PLift (Gate 65536 2752512 3 (-403082722)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_4 : PLift (Gate 65536 2752512 4 (-278526472)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_5 : PLift (Gate 65536 2752512 5 (-204770957)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_6 : PLift (Gate 65536 2752512 6 (-153410608)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_7 : PLift (Gate 65536 2752512 7 (-117271986)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_8 : PLift (Gate 65536 2752512 8 (-89318786)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_9 : PLift (Gate 65536 2752512 9 (-66255796)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_10 : PLift (Gate 65536 2752512 10 (-48413274)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_11 : PLift (Gate 65536 2752512 11 (-33344980)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_12 : PLift (Gate 65536 2752512 12 (-19800685)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_13 : PLift (Gate 65536 2752512 13 (-8404382)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c58_14 : PLift (Gate 65536 2752512 14 (-481999)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2752512 : raw 65536 2752512 = (-3939307507 : Int) :=
  rowTotals 65536 2752512 (-785429986) (-1084125725) (-646669149) (-403082722) (-278526472) (-204770957) (-153410608) (-117271986) (-89318786) (-66255796) (-48413274) (-33344980) (-19800685) (-8404382) (-481999) c58_0.down c58_1.down c58_2.down c58_3.down c58_4.down c58_5.down c58_6.down c58_7.down c58_8.down c58_9.down c58_10.down c58_11.down c58_12.down c58_13.down c58_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_0 : PLift (Gate 65536 2818048 0 (-785211989)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_1 : PLift (Gate 65536 2818048 1 (-1075249851)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_2 : PLift (Gate 65536 2818048 2 (-633040401)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_3 : PLift (Gate 65536 2818048 3 (-394982460)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_4 : PLift (Gate 65536 2818048 4 (-272484229)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_5 : PLift (Gate 65536 2818048 5 (-200380897)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_6 : PLift (Gate 65536 2818048 6 (-149556268)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_7 : PLift (Gate 65536 2818048 7 (-114354192)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_8 : PLift (Gate 65536 2818048 8 (-86821784)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_9 : PLift (Gate 65536 2818048 9 (-63951547)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_10 : PLift (Gate 65536 2818048 10 (-46493985)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_11 : PLift (Gate 65536 2818048 11 (-31757945)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_12 : PLift (Gate 65536 2818048 12 (-17983258)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_13 : PLift (Gate 65536 2818048 13 (-7006593)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c59_14 : PLift (Gate 65536 2818048 14 (-127592)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2818048 : raw 65536 2818048 = (-3879402991 : Int) :=
  rowTotals 65536 2818048 (-785211989) (-1075249851) (-633040401) (-394982460) (-272484229) (-200380897) (-149556268) (-114354192) (-86821784) (-63951547) (-46493985) (-31757945) (-17983258) (-7006593) (-127592) c59_0.down c59_1.down c59_2.down c59_3.down c59_4.down c59_5.down c59_6.down c59_7.down c59_8.down c59_9.down c59_10.down c59_11.down c59_12.down c59_13.down c59_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_0 : PLift (Gate 65536 2883584 0 (-785642874)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_1 : PLift (Gate 65536 2883584 1 (-1066419643)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_2 : PLift (Gate 65536 2883584 2 (-619872556)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_3 : PLift (Gate 65536 2883584 3 (-386829961)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_4 : PLift (Gate 65536 2883584 4 (-266665743)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_5 : PLift (Gate 65536 2883584 5 (-195820513)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_6 : PLift (Gate 65536 2883584 6 (-146082279)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_7 : PLift (Gate 65536 2883584 7 (-111575914)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_8 : PLift (Gate 65536 2883584 8 (-84487244)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_9 : PLift (Gate 65536 2883584 9 (-61691626)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_10 : PLift (Gate 65536 2883584 10 (-44649003)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_11 : PLift (Gate 65536 2883584 11 (-30141936)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_12 : PLift (Gate 65536 2883584 12 (-16431658)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_13 : PLift (Gate 65536 2883584 13 (-5645517)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c60_14 : PLift (Gate 65536 2883584 14 (-5184)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2883584 : raw 65536 2883584 = (-3821961651 : Int) :=
  rowTotals 65536 2883584 (-785642874) (-1066419643) (-619872556) (-386829961) (-266665743) (-195820513) (-146082279) (-111575914) (-84487244) (-61691626) (-44649003) (-30141936) (-16431658) (-5645517) (-5184) c60_0.down c60_1.down c60_2.down c60_3.down c60_4.down c60_5.down c60_6.down c60_7.down c60_8.down c60_9.down c60_10.down c60_11.down c60_12.down c60_13.down c60_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_0 : PLift (Gate 65536 2949120 0 (-785538277)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_1 : PLift (Gate 65536 2949120 1 (-1059777719)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_2 : PLift (Gate 65536 2949120 2 (-609337430)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_3 : PLift (Gate 65536 2949120 3 (-380573567)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_4 : PLift (Gate 65536 2949120 4 (-262163790)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_5 : PLift (Gate 65536 2949120 5 (-192415291)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_6 : PLift (Gate 65536 2949120 6 (-143512983)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_7 : PLift (Gate 65536 2949120 7 (-109052711)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_8 : PLift (Gate 65536 2949120 8 (-82286357)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_9 : PLift (Gate 65536 2949120 9 (-59760768)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_10 : PLift (Gate 65536 2949120 10 (-43097421)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_11 : PLift (Gate 65536 2949120 11 (-28554021)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_12 : PLift (Gate 65536 2949120 12 (-15048001)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_13 : PLift (Gate 65536 2949120 13 (-4246170)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c61_14 : PLift (Gate 65536 2949120 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s2949120 : raw 65536 2949120 = (-3775364506 : Int) :=
  rowTotals 65536 2949120 (-785538277) (-1059777719) (-609337430) (-380573567) (-262163790) (-192415291) (-143512983) (-109052711) (-82286357) (-59760768) (-43097421) (-28554021) (-15048001) (-4246170) (0) c61_0.down c61_1.down c61_2.down c61_3.down c61_4.down c61_5.down c61_6.down c61_7.down c61_8.down c61_9.down c61_10.down c61_11.down c61_12.down c61_13.down c61_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_0 : PLift (Gate 65536 3014656 0 (-785210874)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_1 : PLift (Gate 65536 3014656 1 (-1048751569)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_2 : PLift (Gate 65536 3014656 2 (-595287650)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_3 : PLift (Gate 65536 3014656 3 (-370502716)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_4 : PLift (Gate 65536 3014656 4 (-254836813)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_5 : PLift (Gate 65536 3014656 5 (-186751952)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_6 : PLift (Gate 65536 3014656 6 (-138903776)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_7 : PLift (Gate 65536 3014656 7 (-105681748)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_8 : PLift (Gate 65536 3014656 8 (-79253108)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_9 : PLift (Gate 65536 3014656 9 (-57025438)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_10 : PLift (Gate 65536 3014656 10 (-41029884)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_11 : PLift (Gate 65536 3014656 11 (-26486774)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_12 : PLift (Gate 65536 3014656 12 (-13672138)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_13 : PLift (Gate 65536 3014656 13 (-3024022)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c62_14 : PLift (Gate 65536 3014656 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3014656 : raw 65536 3014656 = (-3706418462 : Int) :=
  rowTotals 65536 3014656 (-785210874) (-1048751569) (-595287650) (-370502716) (-254836813) (-186751952) (-138903776) (-105681748) (-79253108) (-57025438) (-41029884) (-26486774) (-13672138) (-3024022) (0) c62_0.down c62_1.down c62_2.down c62_3.down c62_4.down c62_5.down c62_6.down c62_7.down c62_8.down c62_9.down c62_10.down c62_11.down c62_12.down c62_13.down c62_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_0 : PLift (Gate 65536 3080192 0 (-785770026)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_1 : PLift (Gate 65536 3080192 1 (-1040772798)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_2 : PLift (Gate 65536 3080192 2 (-585407083)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_3 : PLift (Gate 65536 3080192 3 (-365386257)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_4 : PLift (Gate 65536 3080192 4 (-250911298)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_5 : PLift (Gate 65536 3080192 5 (-183820691)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_6 : PLift (Gate 65536 3080192 6 (-136113196)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_7 : PLift (Gate 65536 3080192 7 (-103345533)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_8 : PLift (Gate 65536 3080192 8 (-77308191)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_9 : PLift (Gate 65536 3080192 9 (-55387457)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_10 : PLift (Gate 65536 3080192 10 (-39795142)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_11 : PLift (Gate 65536 3080192 11 (-25013717)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_12 : PLift (Gate 65536 3080192 12 (-12388340)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_13 : PLift (Gate 65536 3080192 13 (-2113670)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c63_14 : PLift (Gate 65536 3080192 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3080192 : raw 65536 3080192 = (-3663533399 : Int) :=
  rowTotals 65536 3080192 (-785770026) (-1040772798) (-585407083) (-365386257) (-250911298) (-183820691) (-136113196) (-103345533) (-77308191) (-55387457) (-39795142) (-25013717) (-12388340) (-2113670) (0) c63_0.down c63_1.down c63_2.down c63_3.down c63_4.down c63_5.down c63_6.down c63_7.down c63_8.down c63_9.down c63_10.down c63_11.down c63_12.down c63_13.down c63_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_0 : PLift (Gate 65536 3145728 0 (-785483078)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_1 : PLift (Gate 65536 3145728 1 (-1029368210)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_2 : PLift (Gate 65536 3145728 2 (-572689203)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_3 : PLift (Gate 65536 3145728 3 (-356650489)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_4 : PLift (Gate 65536 3145728 4 (-244866683)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_5 : PLift (Gate 65536 3145728 5 (-179368610)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_6 : PLift (Gate 65536 3145728 6 (-132852251)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_7 : PLift (Gate 65536 3145728 7 (-100708022)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_8 : PLift (Gate 65536 3145728 8 (-74873386)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_9 : PLift (Gate 65536 3145728 9 (-53251748)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_10 : PLift (Gate 65536 3145728 10 (-38095728)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_11 : PLift (Gate 65536 3145728 11 (-23281539)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_12 : PLift (Gate 65536 3145728 12 (-10974876)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_13 : PLift (Gate 65536 3145728 13 (-1359696)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c64_14 : PLift (Gate 65536 3145728 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3145728 : raw 65536 3145728 = (-3603823519 : Int) :=
  rowTotals 65536 3145728 (-785483078) (-1029368210) (-572689203) (-356650489) (-244866683) (-179368610) (-132852251) (-100708022) (-74873386) (-53251748) (-38095728) (-23281539) (-10974876) (-1359696) (0) c64_0.down c64_1.down c64_2.down c64_3.down c64_4.down c64_5.down c64_6.down c64_7.down c64_8.down c64_9.down c64_10.down c64_11.down c64_12.down c64_13.down c64_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_0 : PLift (Gate 65536 3211264 0 (-785301868)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_1 : PLift (Gate 65536 3211264 1 (-1020488454)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_2 : PLift (Gate 65536 3211264 2 (-562629823)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_3 : PLift (Gate 65536 3211264 3 (-350683751)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_4 : PLift (Gate 65536 3211264 4 (-240920315)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_5 : PLift (Gate 65536 3211264 5 (-176111969)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_6 : PLift (Gate 65536 3211264 6 (-130170118)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_7 : PLift (Gate 65536 3211264 7 (-98564093)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_8 : PLift (Gate 65536 3211264 8 (-72956257)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_9 : PLift (Gate 65536 3211264 9 (-51697899)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_10 : PLift (Gate 65536 3211264 10 (-36667667)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_11 : PLift (Gate 65536 3211264 11 (-21891483)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_12 : PLift (Gate 65536 3211264 12 (-9604193)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_13 : PLift (Gate 65536 3211264 13 (-857613)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c65_14 : PLift (Gate 65536 3211264 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3211264 : raw 65536 3211264 = (-3558545503 : Int) :=
  rowTotals 65536 3211264 (-785301868) (-1020488454) (-562629823) (-350683751) (-240920315) (-176111969) (-130170118) (-98564093) (-72956257) (-51697899) (-36667667) (-21891483) (-9604193) (-857613) (0) c65_0.down c65_1.down c65_2.down c65_3.down c65_4.down c65_5.down c65_6.down c65_7.down c65_8.down c65_9.down c65_10.down c65_11.down c65_12.down c65_13.down c65_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_0 : PLift (Gate 65536 3276800 0 (-784818109)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_1 : PLift (Gate 65536 3276800 1 (-1008821273)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_2 : PLift (Gate 65536 3276800 2 (-551529305)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_3 : PLift (Gate 65536 3276800 3 (-343762623)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_4 : PLift (Gate 65536 3276800 4 (-235979470)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_5 : PLift (Gate 65536 3276800 5 (-172216201)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_6 : PLift (Gate 65536 3276800 6 (-127086079)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_7 : PLift (Gate 65536 3276800 7 (-95974032)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_8 : PLift (Gate 65536 3276800 8 (-70579437)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_9 : PLift (Gate 65536 3276800 9 (-49977501)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_10 : PLift (Gate 65536 3276800 10 (-35067156)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_11 : PLift (Gate 65536 3276800 11 (-20530919)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_12 : PLift (Gate 65536 3276800 12 (-8234211)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_13 : PLift (Gate 65536 3276800 13 (-512006)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c66_14 : PLift (Gate 65536 3276800 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3276800 : raw 65536 3276800 = (-3505088322 : Int) :=
  rowTotals 65536 3276800 (-784818109) (-1008821273) (-551529305) (-343762623) (-235979470) (-172216201) (-127086079) (-95974032) (-70579437) (-49977501) (-35067156) (-20530919) (-8234211) (-512006) (0) c66_0.down c66_1.down c66_2.down c66_3.down c66_4.down c66_5.down c66_6.down c66_7.down c66_8.down c66_9.down c66_10.down c66_11.down c66_12.down c66_13.down c66_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_0 : PLift (Gate 65536 3342336 0 (-786246074)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_1 : PLift (Gate 65536 3342336 1 (-1001766987)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_2 : PLift (Gate 65536 3342336 2 (-544416034)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_3 : PLift (Gate 65536 3342336 3 (-338248122)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_4 : PLift (Gate 65536 3342336 4 (-231639012)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_5 : PLift (Gate 65536 3342336 5 (-168819751)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_6 : PLift (Gate 65536 3342336 6 (-124535250)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_7 : PLift (Gate 65536 3342336 7 (-93847455)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_8 : PLift (Gate 65536 3342336 8 (-68659891)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_9 : PLift (Gate 65536 3342336 9 (-48497322)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_10 : PLift (Gate 65536 3342336 10 (-33496615)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_11 : PLift (Gate 65536 3342336 11 (-19367798)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_12 : PLift (Gate 65536 3342336 12 (-7039801)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_13 : PLift (Gate 65536 3342336 13 (-213161)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c67_14 : PLift (Gate 65536 3342336 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3342336 : raw 65536 3342336 = (-3466793273 : Int) :=
  rowTotals 65536 3342336 (-786246074) (-1001766987) (-544416034) (-338248122) (-231639012) (-168819751) (-124535250) (-93847455) (-68659891) (-48497322) (-33496615) (-19367798) (-7039801) (-213161) (0) c67_0.down c67_1.down c67_2.down c67_3.down c67_4.down c67_5.down c67_6.down c67_7.down c67_8.down c67_9.down c67_10.down c67_11.down c67_12.down c67_13.down c67_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_0 : PLift (Gate 65536 3407872 0 (-785656689)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_1 : PLift (Gate 65536 3407872 1 (-991207639)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_2 : PLift (Gate 65536 3407872 2 (-534586622)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_3 : PLift (Gate 65536 3407872 3 (-333057156)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_4 : PLift (Gate 65536 3407872 4 (-228096130)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_5 : PLift (Gate 65536 3407872 5 (-165935950)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_6 : PLift (Gate 65536 3407872 6 (-122402653)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_7 : PLift (Gate 65536 3407872 7 (-92012890)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_8 : PLift (Gate 65536 3407872 8 (-67062033)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_9 : PLift (Gate 65536 3407872 9 (-47285477)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_10 : PLift (Gate 65536 3407872 10 (-32050825)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_11 : PLift (Gate 65536 3407872 11 (-18158323)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_12 : PLift (Gate 65536 3407872 12 (-5952343)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_13 : PLift (Gate 65536 3407872 13 (-39954)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c68_14 : PLift (Gate 65536 3407872 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3407872 : raw 65536 3407872 = (-3423504684 : Int) :=
  rowTotals 65536 3407872 (-785656689) (-991207639) (-534586622) (-333057156) (-228096130) (-165935950) (-122402653) (-92012890) (-67062033) (-47285477) (-32050825) (-18158323) (-5952343) (-39954) (0) c68_0.down c68_1.down c68_2.down c68_3.down c68_4.down c68_5.down c68_6.down c68_7.down c68_8.down c68_9.down c68_10.down c68_11.down c68_12.down c68_13.down c68_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_0 : PLift (Gate 65536 3473408 0 (-785452252)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_1 : PLift (Gate 65536 3473408 1 (-981342968)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_2 : PLift (Gate 65536 3473408 2 (-524975158)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_3 : PLift (Gate 65536 3473408 3 (-326717671)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_4 : PLift (Gate 65536 3473408 4 (-223825425)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_5 : PLift (Gate 65536 3473408 5 (-162869819)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_6 : PLift (Gate 65536 3473408 6 (-119872082)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_7 : PLift (Gate 65536 3473408 7 (-89863553)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_8 : PLift (Gate 65536 3473408 8 (-65015646)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_9 : PLift (Gate 65536 3473408 9 (-45690498)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_10 : PLift (Gate 65536 3473408 10 (-30366963)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_11 : PLift (Gate 65536 3473408 11 (-16951110)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_12 : PLift (Gate 65536 3473408 12 (-4890753)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_13 : PLift (Gate 65536 3473408 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c69_14 : PLift (Gate 65536 3473408 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3473408 : raw 65536 3473408 = (-3377833898 : Int) :=
  rowTotals 65536 3473408 (-785452252) (-981342968) (-524975158) (-326717671) (-223825425) (-162869819) (-119872082) (-89863553) (-65015646) (-45690498) (-30366963) (-16951110) (-4890753) (0) (0) c69_0.down c69_1.down c69_2.down c69_3.down c69_4.down c69_5.down c69_6.down c69_7.down c69_8.down c69_9.down c69_10.down c69_11.down c69_12.down c69_13.down c69_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_0 : PLift (Gate 65536 3538944 0 (-785588160)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_1 : PLift (Gate 65536 3538944 1 (-970611691)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_2 : PLift (Gate 65536 3538944 2 (-515511923)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_3 : PLift (Gate 65536 3538944 3 (-320393340)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_4 : PLift (Gate 65536 3538944 4 (-219146368)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_5 : PLift (Gate 65536 3538944 5 (-158983604)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_6 : PLift (Gate 65536 3538944 6 (-116608139)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_7 : PLift (Gate 65536 3538944 7 (-87048325)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_8 : PLift (Gate 65536 3538944 8 (-62716046)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_9 : PLift (Gate 65536 3538944 9 (-43990362)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_10 : PLift (Gate 65536 3538944 10 (-28672609)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_11 : PLift (Gate 65536 3538944 11 (-15535751)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_12 : PLift (Gate 65536 3538944 12 (-3864224)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_13 : PLift (Gate 65536 3538944 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c70_14 : PLift (Gate 65536 3538944 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3538944 : raw 65536 3538944 = (-3328670542 : Int) :=
  rowTotals 65536 3538944 (-785588160) (-970611691) (-515511923) (-320393340) (-219146368) (-158983604) (-116608139) (-87048325) (-62716046) (-43990362) (-28672609) (-15535751) (-3864224) (0) (0) c70_0.down c70_1.down c70_2.down c70_3.down c70_4.down c70_5.down c70_6.down c70_7.down c70_8.down c70_9.down c70_10.down c70_11.down c70_12.down c70_13.down c70_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_0 : PLift (Gate 65536 3604480 0 (-785402130)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_1 : PLift (Gate 65536 3604480 1 (-959433285)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_2 : PLift (Gate 65536 3604480 2 (-506693044)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_3 : PLift (Gate 65536 3604480 3 (-315122212)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_4 : PLift (Gate 65536 3604480 4 (-215492977)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_5 : PLift (Gate 65536 3604480 5 (-156028540)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_6 : PLift (Gate 65536 3604480 6 (-114441243)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_7 : PLift (Gate 65536 3604480 7 (-85266362)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_8 : PLift (Gate 65536 3604480 8 (-61223588)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_9 : PLift (Gate 65536 3604480 9 (-42729573)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_10 : PLift (Gate 65536 3604480 10 (-27494249)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_11 : PLift (Gate 65536 3604480 11 (-14328242)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_12 : PLift (Gate 65536 3604480 12 (-3030333)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_13 : PLift (Gate 65536 3604480 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c71_14 : PLift (Gate 65536 3604480 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3604480 : raw 65536 3604480 = (-3286685778 : Int) :=
  rowTotals 65536 3604480 (-785402130) (-959433285) (-506693044) (-315122212) (-215492977) (-156028540) (-114441243) (-85266362) (-61223588) (-42729573) (-27494249) (-14328242) (-3030333) (0) (0) c71_0.down c71_1.down c71_2.down c71_3.down c71_4.down c71_5.down c71_6.down c71_7.down c71_8.down c71_9.down c71_10.down c71_11.down c71_12.down c71_13.down c71_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_0 : PLift (Gate 65536 3670016 0 (-785115911)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_1 : PLift (Gate 65536 3670016 1 (-949525179)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_2 : PLift (Gate 65536 3670016 2 (-497339521)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_3 : PLift (Gate 65536 3670016 3 (-308985249)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_4 : PLift (Gate 65536 3670016 4 (-211248168)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_5 : PLift (Gate 65536 3670016 5 (-152832119)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_6 : PLift (Gate 65536 3670016 6 (-112123724)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_7 : PLift (Gate 65536 3670016 7 (-83135244)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_8 : PLift (Gate 65536 3670016 8 (-59538521)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_9 : PLift (Gate 65536 3670016 9 (-41193292)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_10 : PLift (Gate 65536 3670016 10 (-26212904)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_11 : PLift (Gate 65536 3670016 11 (-13142819)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_12 : PLift (Gate 65536 3670016 12 (-2303316)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_13 : PLift (Gate 65536 3670016 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c72_14 : PLift (Gate 65536 3670016 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3670016 : raw 65536 3670016 = (-3242695967 : Int) :=
  rowTotals 65536 3670016 (-785115911) (-949525179) (-497339521) (-308985249) (-211248168) (-152832119) (-112123724) (-83135244) (-59538521) (-41193292) (-26212904) (-13142819) (-2303316) (0) (0) c72_0.down c72_1.down c72_2.down c72_3.down c72_4.down c72_5.down c72_6.down c72_7.down c72_8.down c72_9.down c72_10.down c72_11.down c72_12.down c72_13.down c72_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_0 : PLift (Gate 65536 3735552 0 (-785530075)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_1 : PLift (Gate 65536 3735552 1 (-940374528)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_2 : PLift (Gate 65536 3735552 2 (-490589296)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_3 : PLift (Gate 65536 3735552 3 (-304617800)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_4 : PLift (Gate 65536 3735552 4 (-207923347)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_5 : PLift (Gate 65536 3735552 5 (-150222907)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_6 : PLift (Gate 65536 3735552 6 (-109996012)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_7 : PLift (Gate 65536 3735552 7 (-81343259)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_8 : PLift (Gate 65536 3735552 8 (-58167294)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_9 : PLift (Gate 65536 3735552 9 (-39628695)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_10 : PLift (Gate 65536 3735552 10 (-25201924)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_11 : PLift (Gate 65536 3735552 11 (-12050014)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_12 : PLift (Gate 65536 3735552 12 (-1637464)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_13 : PLift (Gate 65536 3735552 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c73_14 : PLift (Gate 65536 3735552 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3735552 : raw 65536 3735552 = (-3207282615 : Int) :=
  rowTotals 65536 3735552 (-785530075) (-940374528) (-490589296) (-304617800) (-207923347) (-150222907) (-109996012) (-81343259) (-58167294) (-39628695) (-25201924) (-12050014) (-1637464) (0) (0) c73_0.down c73_1.down c73_2.down c73_3.down c73_4.down c73_5.down c73_6.down c73_7.down c73_8.down c73_9.down c73_10.down c73_11.down c73_12.down c73_13.down c73_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_0 : PLift (Gate 65536 3801088 0 (-785485851)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_1 : PLift (Gate 65536 3801088 1 (-929813607)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_2 : PLift (Gate 65536 3801088 2 (-482952100)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_3 : PLift (Gate 65536 3801088 3 (-299749138)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_4 : PLift (Gate 65536 3801088 4 (-204367836)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_5 : PLift (Gate 65536 3801088 5 (-147356579)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_6 : PLift (Gate 65536 3801088 6 (-107709259)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_7 : PLift (Gate 65536 3801088 7 (-79255890)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_8 : PLift (Gate 65536 3801088 8 (-56563599)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_9 : PLift (Gate 65536 3801088 9 (-38168773)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_10 : PLift (Gate 65536 3801088 10 (-24081590)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_11 : PLift (Gate 65536 3801088 11 (-10999354)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_12 : PLift (Gate 65536 3801088 12 (-1121012)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_13 : PLift (Gate 65536 3801088 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c74_14 : PLift (Gate 65536 3801088 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3801088 : raw 65536 3801088 = (-3167624588 : Int) :=
  rowTotals 65536 3801088 (-785485851) (-929813607) (-482952100) (-299749138) (-204367836) (-147356579) (-107709259) (-79255890) (-56563599) (-38168773) (-24081590) (-10999354) (-1121012) (0) (0) c74_0.down c74_1.down c74_2.down c74_3.down c74_4.down c74_5.down c74_6.down c74_7.down c74_8.down c74_9.down c74_10.down c74_11.down c74_12.down c74_13.down c74_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_0 : PLift (Gate 65536 3866624 0 (-785718746)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_1 : PLift (Gate 65536 3866624 1 (-919304003)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_2 : PLift (Gate 65536 3866624 2 (-475308567)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_3 : PLift (Gate 65536 3866624 3 (-295098843)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_4 : PLift (Gate 65536 3866624 4 (-201425175)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_5 : PLift (Gate 65536 3866624 5 (-145180615)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_6 : PLift (Gate 65536 3866624 6 (-105842058)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_7 : PLift (Gate 65536 3866624 7 (-77534675)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_8 : PLift (Gate 65536 3866624 8 (-55291837)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_9 : PLift (Gate 65536 3866624 9 (-36754464)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_10 : PLift (Gate 65536 3866624 10 (-22968057)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_11 : PLift (Gate 65536 3866624 11 (-9974199)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_12 : PLift (Gate 65536 3866624 12 (-738441)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_13 : PLift (Gate 65536 3866624 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c75_14 : PLift (Gate 65536 3866624 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3866624 : raw 65536 3866624 = (-3131139680 : Int) :=
  rowTotals 65536 3866624 (-785718746) (-919304003) (-475308567) (-295098843) (-201425175) (-145180615) (-105842058) (-77534675) (-55291837) (-36754464) (-22968057) (-9974199) (-738441) (0) (0) c75_0.down c75_1.down c75_2.down c75_3.down c75_4.down c75_5.down c75_6.down c75_7.down c75_8.down c75_9.down c75_10.down c75_11.down c75_12.down c75_13.down c75_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_0 : PLift (Gate 65536 3932160 0 (-785058688)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_1 : PLift (Gate 65536 3932160 1 (-908324373)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_2 : PLift (Gate 65536 3932160 2 (-467781586)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_3 : PLift (Gate 65536 3932160 3 (-289720815)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_4 : PLift (Gate 65536 3932160 4 (-197559878)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_5 : PLift (Gate 65536 3932160 5 (-142133482)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_6 : PLift (Gate 65536 3932160 6 (-103615835)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_7 : PLift (Gate 65536 3932160 7 (-75712693)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_8 : PLift (Gate 65536 3932160 8 (-53965462)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_9 : PLift (Gate 65536 3932160 9 (-35430042)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_10 : PLift (Gate 65536 3932160 10 (-21775515)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_11 : PLift (Gate 65536 3932160 11 (-9028759)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_12 : PLift (Gate 65536 3932160 12 (-417294)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_13 : PLift (Gate 65536 3932160 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c76_14 : PLift (Gate 65536 3932160 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3932160 : raw 65536 3932160 = (-3090524422 : Int) :=
  rowTotals 65536 3932160 (-785058688) (-908324373) (-467781586) (-289720815) (-197559878) (-142133482) (-103615835) (-75712693) (-53965462) (-35430042) (-21775515) (-9028759) (-417294) (0) (0) c76_0.down c76_1.down c76_2.down c76_3.down c76_4.down c76_5.down c76_6.down c76_7.down c76_8.down c76_9.down c76_10.down c76_11.down c76_12.down c76_13.down c76_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_0 : PLift (Gate 65536 3997696 0 (-785719014)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_1 : PLift (Gate 65536 3997696 1 (-899497140)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_2 : PLift (Gate 65536 3997696 2 (-461185651)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_3 : PLift (Gate 65536 3997696 3 (-285426408)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_4 : PLift (Gate 65536 3997696 4 (-194553951)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_5 : PLift (Gate 65536 3997696 5 (-139831335)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_6 : PLift (Gate 65536 3997696 6 (-101650482)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_7 : PLift (Gate 65536 3997696 7 (-73976598)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_8 : PLift (Gate 65536 3997696 8 (-52624587)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_9 : PLift (Gate 65536 3997696 9 (-34149544)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_10 : PLift (Gate 65536 3997696 10 (-20497996)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_11 : PLift (Gate 65536 3997696 11 (-8011270)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_12 : PLift (Gate 65536 3997696 12 (-206871)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_13 : PLift (Gate 65536 3997696 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c77_14 : PLift (Gate 65536 3997696 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s3997696 : raw 65536 3997696 = (-3057330847 : Int) :=
  rowTotals 65536 3997696 (-785719014) (-899497140) (-461185651) (-285426408) (-194553951) (-139831335) (-101650482) (-73976598) (-52624587) (-34149544) (-20497996) (-8011270) (-206871) (0) (0) c77_0.down c77_1.down c77_2.down c77_3.down c77_4.down c77_5.down c77_6.down c77_7.down c77_8.down c77_9.down c77_10.down c77_11.down c77_12.down c77_13.down c77_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_0 : PLift (Gate 65536 4063232 0 (-785442720)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_1 : PLift (Gate 65536 4063232 1 (-890636458)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_2 : PLift (Gate 65536 4063232 2 (-454303113)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_3 : PLift (Gate 65536 4063232 3 (-281260718)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_4 : PLift (Gate 65536 4063232 4 (-191711639)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_5 : PLift (Gate 65536 4063232 5 (-137546034)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_6 : PLift (Gate 65536 4063232 6 (-100001581)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_7 : PLift (Gate 65536 4063232 7 (-72389241)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_8 : PLift (Gate 65536 4063232 8 (-51425847)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_9 : PLift (Gate 65536 4063232 9 (-33146881)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_10 : PLift (Gate 65536 4063232 10 (-19448844)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_11 : PLift (Gate 65536 4063232 11 (-7059863)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_12 : PLift (Gate 65536 4063232 12 (-97077)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_13 : PLift (Gate 65536 4063232 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c78_14 : PLift (Gate 65536 4063232 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4063232 : raw 65536 4063232 = (-3024470016 : Int) :=
  rowTotals 65536 4063232 (-785442720) (-890636458) (-454303113) (-281260718) (-191711639) (-137546034) (-100001581) (-72389241) (-51425847) (-33146881) (-19448844) (-7059863) (-97077) (0) (0) c78_0.down c78_1.down c78_2.down c78_3.down c78_4.down c78_5.down c78_6.down c78_7.down c78_8.down c78_9.down c78_10.down c78_11.down c78_12.down c78_13.down c78_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_0 : PLift (Gate 65536 4128768 0 (-785154401)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_1 : PLift (Gate 65536 4128768 1 (-881115819)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_2 : PLift (Gate 65536 4128768 2 (-447540784)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_3 : PLift (Gate 65536 4128768 3 (-276652860)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_4 : PLift (Gate 65536 4128768 4 (-188307336)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_5 : PLift (Gate 65536 4128768 5 (-135031523)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_6 : PLift (Gate 65536 4128768 6 (-97826809)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_7 : PLift (Gate 65536 4128768 7 (-70629629)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_8 : PLift (Gate 65536 4128768 8 (-50046807)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_9 : PLift (Gate 65536 4128768 9 (-31987710)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_10 : PLift (Gate 65536 4128768 10 (-18366061)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_11 : PLift (Gate 65536 4128768 11 (-6117584)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_12 : PLift (Gate 65536 4128768 12 (-25861)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_13 : PLift (Gate 65536 4128768 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c79_14 : PLift (Gate 65536 4128768 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4128768 : raw 65536 4128768 = (-2988803184 : Int) :=
  rowTotals 65536 4128768 (-785154401) (-881115819) (-447540784) (-276652860) (-188307336) (-135031523) (-97826809) (-70629629) (-50046807) (-31987710) (-18366061) (-6117584) (-25861) (0) (0) c79_0.down c79_1.down c79_2.down c79_3.down c79_4.down c79_5.down c79_6.down c79_7.down c79_8.down c79_9.down c79_10.down c79_11.down c79_12.down c79_13.down c79_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_0 : PLift (Gate 65536 4194304 0 (-785592987)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_1 : PLift (Gate 65536 4194304 1 (-872622597)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_2 : PLift (Gate 65536 4194304 2 (-441869802)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_3 : PLift (Gate 65536 4194304 3 (-273320566)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_4 : PLift (Gate 65536 4194304 4 (-185616217)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_5 : PLift (Gate 65536 4194304 5 (-132982676)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_6 : PLift (Gate 65536 4194304 6 (-96096088)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_7 : PLift (Gate 65536 4194304 7 (-69172415)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_8 : PLift (Gate 65536 4194304 8 (-48712862)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_9 : PLift (Gate 65536 4194304 9 (-31010320)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_10 : PLift (Gate 65536 4194304 10 (-17371799)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_11 : PLift (Gate 65536 4194304 11 (-5230556)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_12 : PLift (Gate 65536 4194304 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_13 : PLift (Gate 65536 4194304 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c80_14 : PLift (Gate 65536 4194304 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4194304 : raw 65536 4194304 = (-2959598885 : Int) :=
  rowTotals 65536 4194304 (-785592987) (-872622597) (-441869802) (-273320566) (-185616217) (-132982676) (-96096088) (-69172415) (-48712862) (-31010320) (-17371799) (-5230556) (0) (0) (0) c80_0.down c80_1.down c80_2.down c80_3.down c80_4.down c80_5.down c80_6.down c80_7.down c80_8.down c80_9.down c80_10.down c80_11.down c80_12.down c80_13.down c80_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_0 : PLift (Gate 65536 4259840 0 (-785249462)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_1 : PLift (Gate 65536 4259840 1 (-862794709)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_2 : PLift (Gate 65536 4259840 2 (-435542659)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_3 : PLift (Gate 65536 4259840 3 (-269468958)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_4 : PLift (Gate 65536 4259840 4 (-182908251)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_5 : PLift (Gate 65536 4259840 5 (-131222918)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_6 : PLift (Gate 65536 4259840 6 (-94614177)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_7 : PLift (Gate 65536 4259840 7 (-67983434)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_8 : PLift (Gate 65536 4259840 8 (-47548969)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_9 : PLift (Gate 65536 4259840 9 (-30072350)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_10 : PLift (Gate 65536 4259840 10 (-16548534)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_11 : PLift (Gate 65536 4259840 11 (-4451154)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_12 : PLift (Gate 65536 4259840 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_13 : PLift (Gate 65536 4259840 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c81_14 : PLift (Gate 65536 4259840 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4259840 : raw 65536 4259840 = (-2928405575 : Int) :=
  rowTotals 65536 4259840 (-785249462) (-862794709) (-435542659) (-269468958) (-182908251) (-131222918) (-94614177) (-67983434) (-47548969) (-30072350) (-16548534) (-4451154) (0) (0) (0) c81_0.down c81_1.down c81_2.down c81_3.down c81_4.down c81_5.down c81_6.down c81_7.down c81_8.down c81_9.down c81_10.down c81_11.down c81_12.down c81_13.down c81_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_0 : PLift (Gate 65536 4325376 0 (-786014924)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_1 : PLift (Gate 65536 4325376 1 (-855404235)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_2 : PLift (Gate 65536 4325376 2 (-429606382)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_3 : PLift (Gate 65536 4325376 3 (-265589951)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_4 : PLift (Gate 65536 4325376 4 (-180293886)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_5 : PLift (Gate 65536 4325376 5 (-129251643)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_6 : PLift (Gate 65536 4325376 6 (-92945256)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_7 : PLift (Gate 65536 4325376 7 (-66756375)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_8 : PLift (Gate 65536 4325376 8 (-46271296)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_9 : PLift (Gate 65536 4325376 9 (-28985446)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_10 : PLift (Gate 65536 4325376 10 (-15618842)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_11 : PLift (Gate 65536 4325376 11 (-3716161)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_12 : PLift (Gate 65536 4325376 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_13 : PLift (Gate 65536 4325376 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c82_14 : PLift (Gate 65536 4325376 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4325376 : raw 65536 4325376 = (-2900454397 : Int) :=
  rowTotals 65536 4325376 (-786014924) (-855404235) (-429606382) (-265589951) (-180293886) (-129251643) (-92945256) (-66756375) (-46271296) (-28985446) (-15618842) (-3716161) (0) (0) (0) c82_0.down c82_1.down c82_2.down c82_3.down c82_4.down c82_5.down c82_6.down c82_7.down c82_8.down c82_9.down c82_10.down c82_11.down c82_12.down c82_13.down c82_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_0 : PLift (Gate 65536 4390912 0 (-785442421)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_1 : PLift (Gate 65536 4390912 1 (-846217017)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_2 : PLift (Gate 65536 4390912 2 (-422839281)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_3 : PLift (Gate 65536 4390912 3 (-260768978)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_4 : PLift (Gate 65536 4390912 4 (-176427085)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_5 : PLift (Gate 65536 4390912 5 (-126083947)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_6 : PLift (Gate 65536 4390912 6 (-90383137)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_7 : PLift (Gate 65536 4390912 7 (-64776717)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_8 : PLift (Gate 65536 4390912 8 (-44480761)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_9 : PLift (Gate 65536 4390912 9 (-27644575)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_10 : PLift (Gate 65536 4390912 10 (-14629895)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_11 : PLift (Gate 65536 4390912 11 (-3066616)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_12 : PLift (Gate 65536 4390912 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_13 : PLift (Gate 65536 4390912 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c83_14 : PLift (Gate 65536 4390912 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4390912 : raw 65536 4390912 = (-2862760430 : Int) :=
  rowTotals 65536 4390912 (-785442421) (-846217017) (-422839281) (-260768978) (-176427085) (-126083947) (-90383137) (-64776717) (-44480761) (-27644575) (-14629895) (-3066616) (0) (0) (0) c83_0.down c83_1.down c83_2.down c83_3.down c83_4.down c83_5.down c83_6.down c83_7.down c83_8.down c83_9.down c83_10.down c83_11.down c83_12.down c83_13.down c83_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_0 : PLift (Gate 65536 4456448 0 (-785398968)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_1 : PLift (Gate 65536 4456448 1 (-836518267)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_2 : PLift (Gate 65536 4456448 2 (-417372376)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_3 : PLift (Gate 65536 4456448 3 (-257601769)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_4 : PLift (Gate 65536 4456448 4 (-174494357)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_5 : PLift (Gate 65536 4456448 5 (-124585138)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_6 : PLift (Gate 65536 4456448 6 (-89086577)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_7 : PLift (Gate 65536 4456448 7 (-63710685)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_8 : PLift (Gate 65536 4456448 8 (-43482595)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_9 : PLift (Gate 65536 4456448 9 (-26627534)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_10 : PLift (Gate 65536 4456448 10 (-13749341)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_11 : PLift (Gate 65536 4456448 11 (-2542248)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_12 : PLift (Gate 65536 4456448 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_13 : PLift (Gate 65536 4456448 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c84_14 : PLift (Gate 65536 4456448 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4456448 : raw 65536 4456448 = (-2835169855 : Int) :=
  rowTotals 65536 4456448 (-785398968) (-836518267) (-417372376) (-257601769) (-174494357) (-124585138) (-89086577) (-63710685) (-43482595) (-26627534) (-13749341) (-2542248) (0) (0) (0) c84_0.down c84_1.down c84_2.down c84_3.down c84_4.down c84_5.down c84_6.down c84_7.down c84_8.down c84_9.down c84_10.down c84_11.down c84_12.down c84_13.down c84_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_0 : PLift (Gate 65536 4521984 0 (-785081773)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_1 : PLift (Gate 65536 4521984 1 (-827613556)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_2 : PLift (Gate 65536 4521984 2 (-412331338)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_3 : PLift (Gate 65536 4521984 3 (-254246543)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_4 : PLift (Gate 65536 4521984 4 (-171986286)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_5 : PLift (Gate 65536 4521984 5 (-122665916)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_6 : PLift (Gate 65536 4521984 6 (-87437961)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_7 : PLift (Gate 65536 4521984 7 (-62490583)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_8 : PLift (Gate 65536 4521984 8 (-42287207)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_9 : PLift (Gate 65536 4521984 9 (-25620656)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_10 : PLift (Gate 65536 4521984 10 (-12822865)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_11 : PLift (Gate 65536 4521984 11 (-2064639)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_12 : PLift (Gate 65536 4521984 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_13 : PLift (Gate 65536 4521984 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c85_14 : PLift (Gate 65536 4521984 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4521984 : raw 65536 4521984 = (-2806649323 : Int) :=
  rowTotals 65536 4521984 (-785081773) (-827613556) (-412331338) (-254246543) (-171986286) (-122665916) (-87437961) (-62490583) (-42287207) (-25620656) (-12822865) (-2064639) (0) (0) (0) c85_0.down c85_1.down c85_2.down c85_3.down c85_4.down c85_5.down c85_6.down c85_7.down c85_8.down c85_9.down c85_10.down c85_11.down c85_12.down c85_13.down c85_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_0 : PLift (Gate 65536 4587520 0 (-786182688)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_1 : PLift (Gate 65536 4587520 1 (-819617114)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_2 : PLift (Gate 65536 4587520 2 (-407248090)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_3 : PLift (Gate 65536 4587520 3 (-251293895)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_4 : PLift (Gate 65536 4587520 4 (-169776010)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_5 : PLift (Gate 65536 4587520 5 (-121258621)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_6 : PLift (Gate 65536 4587520 6 (-86217761)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_7 : PLift (Gate 65536 4587520 7 (-61644960)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_8 : PLift (Gate 65536 4587520 8 (-41443837)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_9 : PLift (Gate 65536 4587520 9 (-24829670)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_10 : PLift (Gate 65536 4587520 10 (-12068711)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_11 : PLift (Gate 65536 4587520 11 (-1651193)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_12 : PLift (Gate 65536 4587520 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_13 : PLift (Gate 65536 4587520 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c86_14 : PLift (Gate 65536 4587520 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4587520 : raw 65536 4587520 = (-2783232550 : Int) :=
  rowTotals 65536 4587520 (-786182688) (-819617114) (-407248090) (-251293895) (-169776010) (-121258621) (-86217761) (-61644960) (-41443837) (-24829670) (-12068711) (-1651193) (0) (0) (0) c86_0.down c86_1.down c86_2.down c86_3.down c86_4.down c86_5.down c86_6.down c86_7.down c86_8.down c86_9.down c86_10.down c86_11.down c86_12.down c86_13.down c86_14.down

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_0 : PLift (Gate 65536 4653056 0 (-785265209)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_1 : PLift (Gate 65536 4653056 1 (-809035365)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_2 : PLift (Gate 65536 4653056 2 (-400650286)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_3 : PLift (Gate 65536 4653056 3 (-247259388)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_4 : PLift (Gate 65536 4653056 4 (-166923208)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_5 : PLift (Gate 65536 4653056 5 (-118964523)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_6 : PLift (Gate 65536 4653056 6 (-84313763)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_7 : PLift (Gate 65536 4653056 7 (-60190537)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_8 : PLift (Gate 65536 4653056 8 (-40224543)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_9 : PLift (Gate 65536 4653056 9 (-23804314)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_10 : PLift (Gate 65536 4653056 10 (-11112929)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_11 : PLift (Gate 65536 4653056 11 (-1256180)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_12 : PLift (Gate 65536 4653056 12 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_13 : PLift (Gate 65536 4653056 13 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def c87_14 : PLift (Gate 65536 4653056 14 (0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem s4653056 : raw 65536 4653056 = (-2749000245 : Int) :=
  rowTotals 65536 4653056 (-785265209) (-809035365) (-400650286) (-247259388) (-166923208) (-118964523) (-84313763) (-60190537) (-40224543) (-23804314) (-11112929) (-1256180) (0) (0) (0) c87_0.down c87_1.down c87_2.down c87_3.down c87_4.down c87_5.down c87_6.down c87_7.down c87_8.down c87_9.down c87_10.down c87_11.down c87_12.down c87_13.down c87_14.down
end W844MiddleSlice4_1.ScalarRows

section
namespace W844Interval4_1

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 0 + v

theorem initialState : At 0 0 := by simp [At]

private theorem delta65536 : W844MiddleSlice4_1.W844Large4.runL 32768 2 0 = (-13215863660 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 0]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 0 + (W844MiddleSlice4_1.ScalarRows.raw 32768 32768 + 0)) = (-13215863660 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s0, W844MiddleSlice4_1.ScalarRows.s32768] <;> decide

theorem m65536 : At 65536 (-13215863660) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 0) 32768 2 (-13215863660) initialState
    (he := delta65536) (hadd := by omega)
private theorem delta131072 : W844MiddleSlice4_1.W844Large4.runL 32768 2 65536 = (-12124593853 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 65536]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 65536 + (W844MiddleSlice4_1.ScalarRows.raw 32768 98304 + 0)) = (-12124593853 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s65536, W844MiddleSlice4_1.ScalarRows.s98304] <;> decide

theorem m131072 : At 131072 (-25340457513) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 65536) 32768 2 (-12124593853) m65536
    (he := delta131072) (hadd := by omega)
private theorem delta196608 : W844MiddleSlice4_1.W844Large4.runL 32768 2 131072 = (-11858619188 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 131072]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 131072 + (W844MiddleSlice4_1.ScalarRows.raw 32768 163840 + 0)) = (-11858619188 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s131072, W844MiddleSlice4_1.ScalarRows.s163840] <;> decide

theorem m196608 : At 196608 (-37199076701) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 131072) 32768 2 (-11858619188) m131072
    (he := delta196608) (hadd := by omega)
private theorem delta262144 : W844MiddleSlice4_1.W844Large4.runL 32768 2 196608 = (-11626617461 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 196608]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 196608 + (W844MiddleSlice4_1.ScalarRows.raw 32768 229376 + 0)) = (-11626617461 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s196608, W844MiddleSlice4_1.ScalarRows.s229376] <;> decide

theorem m262144 : At 262144 (-48825694162) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 196608) 32768 2 (-11626617461) m196608
    (he := delta262144) (hadd := by omega)
private theorem delta327680 : W844MiddleSlice4_1.W844Large4.runL 32768 2 262144 = (-11123994171 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 262144]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 262144 + (W844MiddleSlice4_1.ScalarRows.raw 32768 294912 + 0)) = (-11123994171 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s262144, W844MiddleSlice4_1.ScalarRows.s294912] <;> decide

theorem m327680 : At 327680 (-59949688333) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 262144) 32768 2 (-11123994171) m262144
    (he := delta327680) (hadd := by omega)
private theorem delta393216 : W844MiddleSlice4_1.W844Large4.runL 32768 2 327680 = (-10575619462 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 327680]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 327680 + (W844MiddleSlice4_1.ScalarRows.raw 32768 360448 + 0)) = (-10575619462 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s327680, W844MiddleSlice4_1.ScalarRows.s360448] <;> decide

theorem m393216 : At 393216 (-70525307795) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 327680) 32768 2 (-10575619462) m327680
    (he := delta393216) (hadd := by omega)
private theorem delta458752 : W844MiddleSlice4_1.W844Large4.runL 32768 2 393216 = (-10029647819 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 393216]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 393216 + (W844MiddleSlice4_1.ScalarRows.raw 32768 425984 + 0)) = (-10029647819 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s393216, W844MiddleSlice4_1.ScalarRows.s425984] <;> decide

theorem m458752 : At 458752 (-80554955614) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 393216) 32768 2 (-10029647819) m393216
    (he := delta458752) (hadd := by omega)
private theorem delta524288 : W844MiddleSlice4_1.W844Large4.runL 32768 2 458752 = (-9516934532 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 458752]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 458752 + (W844MiddleSlice4_1.ScalarRows.raw 32768 491520 + 0)) = (-9516934532 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s458752, W844MiddleSlice4_1.ScalarRows.s491520] <;> decide

theorem m524288 : At 524288 (-90071890146) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 458752) 32768 2 (-9516934532) m458752
    (he := delta524288) (hadd := by omega)
private theorem delta589824 : W844MiddleSlice4_1.W844Large4.runL 32768 2 524288 = (-9117171529 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 524288]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 524288 + (W844MiddleSlice4_1.ScalarRows.raw 32768 557056 + 0)) = (-9117171529 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s524288, W844MiddleSlice4_1.ScalarRows.s557056] <;> decide

theorem m589824 : At 589824 (-99189061675) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 524288) 32768 2 (-9117171529) m524288
    (he := delta589824) (hadd := by omega)
private theorem delta655360 : W844MiddleSlice4_1.W844Large4.runL 32768 2 589824 = (-8695512462 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 589824]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 589824 + (W844MiddleSlice4_1.ScalarRows.raw 32768 622592 + 0)) = (-8695512462 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s589824, W844MiddleSlice4_1.ScalarRows.s622592] <;> decide

theorem m655360 : At 655360 (-107884574137) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 589824) 32768 2 (-8695512462) m589824
    (he := delta655360) (hadd := by omega)
private theorem delta720896 : W844MiddleSlice4_1.W844Large4.runL 32768 2 655360 = (-8355720571 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 655360]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 655360 + (W844MiddleSlice4_1.ScalarRows.raw 32768 688128 + 0)) = (-8355720571 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s655360, W844MiddleSlice4_1.ScalarRows.s688128] <;> decide

theorem m720896 : At 720896 (-116240294708) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 655360) 32768 2 (-8355720571) m655360
    (he := delta720896) (hadd := by omega)
private theorem delta786432 : W844MiddleSlice4_1.W844Large4.runL 32768 2 720896 = (-8043502796 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 720896]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 720896 + (W844MiddleSlice4_1.ScalarRows.raw 32768 753664 + 0)) = (-8043502796 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s720896, W844MiddleSlice4_1.ScalarRows.s753664] <;> decide

theorem m786432 : At 786432 (-124283797504) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 720896) 32768 2 (-8043502796) m720896
    (he := delta786432) (hadd := by omega)
private theorem delta851968 : W844MiddleSlice4_1.W844Large4.runL 32768 2 786432 = (-7747332663 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 786432]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 786432 + (W844MiddleSlice4_1.ScalarRows.raw 32768 819200 + 0)) = (-7747332663 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s786432, W844MiddleSlice4_1.ScalarRows.s819200] <;> decide

theorem m851968 : At 851968 (-132031130167) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 786432) 32768 2 (-7747332663) m786432
    (he := delta851968) (hadd := by omega)
private theorem delta917504 : W844MiddleSlice4_1.W844Large4.runL 32768 2 851968 = (-7481682264 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 851968]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 851968 + (W844MiddleSlice4_1.ScalarRows.raw 32768 884736 + 0)) = (-7481682264 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s851968, W844MiddleSlice4_1.ScalarRows.s884736] <;> decide

theorem m917504 : At 917504 (-139512812431) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 851968) 32768 2 (-7481682264) m851968
    (he := delta917504) (hadd := by omega)
private theorem delta983040 : W844MiddleSlice4_1.W844Large4.runL 32768 2 917504 = (-7244382116 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 917504]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 917504 + (W844MiddleSlice4_1.ScalarRows.raw 32768 950272 + 0)) = (-7244382116 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s917504, W844MiddleSlice4_1.ScalarRows.s950272] <;> decide

theorem m983040 : At 983040 (-146757194547) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 917504) 32768 2 (-7244382116) m917504
    (he := delta983040) (hadd := by omega)
private theorem delta1048576 : W844MiddleSlice4_1.W844Large4.runL 32768 2 983040 = (-7005722071 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 983040]
  change (W844MiddleSlice4_1.ScalarRows.raw 32768 983040 + (W844MiddleSlice4_1.ScalarRows.raw 32768 1015808 + 0)) = (-7005722071 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s983040, W844MiddleSlice4_1.ScalarRows.s1015808] <;> decide

theorem m1048576 : At 1048576 (-153762916618) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 983040) 32768 2 (-7005722071) m983040
    (he := delta1048576) (hadd := by omega)
private theorem delta1310720 : W844MiddleSlice4_1.W844Large4.runL 65536 4 1048576 = (-26065367701 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 1048576]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 1048576 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1114112 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1179648 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1245184 + 0)))) = (-26065367701 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s1048576, W844MiddleSlice4_1.ScalarRows.s1114112, W844MiddleSlice4_1.ScalarRows.s1179648, W844MiddleSlice4_1.ScalarRows.s1245184] <;> decide

theorem m1310720 : At 1310720 (-179828284319) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 1048576) 65536 4 (-26065367701) m1048576
    (he := delta1310720) (hadd := by omega)
private theorem delta1572864 : W844MiddleSlice4_1.W844Large4.runL 65536 4 1310720 = (-23449238449 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 1310720]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 1310720 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1376256 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1441792 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1507328 + 0)))) = (-23449238449 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s1310720, W844MiddleSlice4_1.ScalarRows.s1376256, W844MiddleSlice4_1.ScalarRows.s1441792, W844MiddleSlice4_1.ScalarRows.s1507328] <;> decide

theorem m1572864 : At 1572864 (-203277522768) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 1310720) 65536 4 (-23449238449) m1310720
    (he := delta1572864) (hadd := by omega)
private theorem delta1835008 : W844MiddleSlice4_1.W844Large4.runL 65536 4 1572864 = (-21362479375 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 1572864]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 1572864 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1638400 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1703936 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1769472 + 0)))) = (-21362479375 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s1572864, W844MiddleSlice4_1.ScalarRows.s1638400, W844MiddleSlice4_1.ScalarRows.s1703936, W844MiddleSlice4_1.ScalarRows.s1769472] <;> decide

theorem m1835008 : At 1835008 (-224640002143) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 1572864) 65536 4 (-21362479375) m1572864
    (he := delta1835008) (hadd := by omega)
private theorem delta2097152 : W844MiddleSlice4_1.W844Large4.runL 65536 4 1835008 = (-19672094904 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 1835008]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 1835008 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1900544 + (W844MiddleSlice4_1.ScalarRows.raw 65536 1966080 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2031616 + 0)))) = (-19672094904 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s1835008, W844MiddleSlice4_1.ScalarRows.s1900544, W844MiddleSlice4_1.ScalarRows.s1966080, W844MiddleSlice4_1.ScalarRows.s2031616] <;> decide

theorem m2097152 : At 2097152 (-244312097047) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 1835008) 65536 4 (-19672094904) m1835008
    (he := delta2097152) (hadd := by omega)
private theorem delta2359296 : W844MiddleSlice4_1.W844Large4.runL 65536 4 2097152 = (-18208773446 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 2097152]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 2097152 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2162688 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2228224 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2293760 + 0)))) = (-18208773446 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s2097152, W844MiddleSlice4_1.ScalarRows.s2162688, W844MiddleSlice4_1.ScalarRows.s2228224, W844MiddleSlice4_1.ScalarRows.s2293760] <;> decide

theorem m2359296 : At 2359296 (-262520870493) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 2097152) 65536 4 (-18208773446) m2097152
    (he := delta2359296) (hadd := by omega)
private theorem delta2621440 : W844MiddleSlice4_1.W844Large4.runL 65536 4 2359296 = (-16985918312 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 2359296]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 2359296 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2424832 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2490368 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2555904 + 0)))) = (-16985918312 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s2359296, W844MiddleSlice4_1.ScalarRows.s2424832, W844MiddleSlice4_1.ScalarRows.s2490368, W844MiddleSlice4_1.ScalarRows.s2555904] <;> decide

theorem m2621440 : At 2621440 (-279506788805) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 2359296) 65536 4 (-16985918312) m2359296
    (he := delta2621440) (hadd := by omega)
private theorem delta2883584 : W844MiddleSlice4_1.W844Large4.runL 65536 4 2621440 = (-15894031257 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 2621440]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 2621440 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2686976 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2752512 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2818048 + 0)))) = (-15894031257 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s2621440, W844MiddleSlice4_1.ScalarRows.s2686976, W844MiddleSlice4_1.ScalarRows.s2752512, W844MiddleSlice4_1.ScalarRows.s2818048] <;> decide

theorem m2883584 : At 2883584 (-295400820062) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 2621440) 65536 4 (-15894031257) m2621440
    (he := delta2883584) (hadd := by omega)
private theorem delta3145728 : W844MiddleSlice4_1.W844Large4.runL 65536 4 2883584 = (-14967278018 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 2883584]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 2883584 + (W844MiddleSlice4_1.ScalarRows.raw 65536 2949120 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3014656 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3080192 + 0)))) = (-14967278018 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s2883584, W844MiddleSlice4_1.ScalarRows.s2949120, W844MiddleSlice4_1.ScalarRows.s3014656, W844MiddleSlice4_1.ScalarRows.s3080192] <;> decide

theorem m3145728 : At 3145728 (-310368098080) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 2883584) 65536 4 (-14967278018) m2883584
    (he := delta3145728) (hadd := by omega)
private theorem delta3407872 : W844MiddleSlice4_1.W844Large4.runL 65536 4 3145728 = (-14134250617 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 3145728]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 3145728 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3211264 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3276800 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3342336 + 0)))) = (-14134250617 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s3145728, W844MiddleSlice4_1.ScalarRows.s3211264, W844MiddleSlice4_1.ScalarRows.s3276800, W844MiddleSlice4_1.ScalarRows.s3342336] <;> decide

theorem m3407872 : At 3407872 (-324502348697) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 3145728) 65536 4 (-14134250617) m3145728
    (he := delta3407872) (hadd := by omega)
private theorem delta3670016 : W844MiddleSlice4_1.W844Large4.runL 65536 4 3407872 = (-13416694902 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 3407872]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 3407872 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3473408 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3538944 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3604480 + 0)))) = (-13416694902 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s3407872, W844MiddleSlice4_1.ScalarRows.s3473408, W844MiddleSlice4_1.ScalarRows.s3538944, W844MiddleSlice4_1.ScalarRows.s3604480] <;> decide

theorem m3670016 : At 3670016 (-337919043599) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 3407872) 65536 4 (-13416694902) m3407872
    (he := delta3670016) (hadd := by omega)
private theorem delta3932160 : W844MiddleSlice4_1.W844Large4.runL 65536 4 3670016 = (-12748742850 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 3670016]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 3670016 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3735552 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3801088 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3866624 + 0)))) = (-12748742850 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s3670016, W844MiddleSlice4_1.ScalarRows.s3735552, W844MiddleSlice4_1.ScalarRows.s3801088, W844MiddleSlice4_1.ScalarRows.s3866624] <;> decide

theorem m3932160 : At 3932160 (-350667786449) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 3670016) 65536 4 (-12748742850) m3670016
    (he := delta3932160) (hadd := by omega)
private theorem delta4194304 : W844MiddleSlice4_1.W844Large4.runL 65536 4 3932160 = (-12161128469 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 3932160]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 3932160 + (W844MiddleSlice4_1.ScalarRows.raw 65536 3997696 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4063232 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4128768 + 0)))) = (-12161128469 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s3932160, W844MiddleSlice4_1.ScalarRows.s3997696, W844MiddleSlice4_1.ScalarRows.s4063232, W844MiddleSlice4_1.ScalarRows.s4128768] <;> decide

theorem m4194304 : At 4194304 (-362828914918) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 3932160) 65536 4 (-12161128469) m3932160
    (he := delta4194304) (hadd := by omega)
private theorem delta4456448 : W844MiddleSlice4_1.W844Large4.runL 65536 4 4194304 = (-11651219287 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 4194304]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 4194304 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4259840 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4325376 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4390912 + 0)))) = (-11651219287 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s4194304, W844MiddleSlice4_1.ScalarRows.s4259840, W844MiddleSlice4_1.ScalarRows.s4325376, W844MiddleSlice4_1.ScalarRows.s4390912] <;> decide

theorem m4456448 : At 4456448 (-374480134205) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 4194304) 65536 4 (-11651219287) m4194304
    (he := delta4456448) (hadd := by omega)
private theorem delta4718592 : W844MiddleSlice4_1.W844Large4.runL 65536 4 4456448 = (-11174051973 : ℤ) := by
  rw [← W844MiddleSlice4_1.Joined.run_eq 65536 4 4456448]
  change (W844MiddleSlice4_1.ScalarRows.raw 65536 4456448 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4521984 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4587520 + (W844MiddleSlice4_1.ScalarRows.raw 65536 4653056 + 0)))) = (-11174051973 : ℤ)
  rw [W844MiddleSlice4_1.ScalarRows.s4456448, W844MiddleSlice4_1.ScalarRows.s4521984, W844MiddleSlice4_1.ScalarRows.s4587520, W844MiddleSlice4_1.ScalarRows.s4653056] <;> decide

theorem m4718592 : At 4718592 (-385654186178) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 4456448) 65536 4 (-11174051973) m4456448
    (he := delta4718592) (hadd := by omega)

end W844Interval4_1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  have hp (a : ℕ) : W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 a = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 a :=
    W844MiddleSlice4_1.PublicPrefix.part_eq_state 30110134441897 31110 2343 175 a
      (by decide) (by decide) (by decide) (fun m hm => by nlinarith)
  change W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 4718592 = (-385654186178 : ℤ)
  rw [hp 4718592]
  simpa only [W844Interval4_1.At, W844MiddleSlice4_1.H2MiddleChain.start, zero_add] using W844Interval4_1.m4718592
end
