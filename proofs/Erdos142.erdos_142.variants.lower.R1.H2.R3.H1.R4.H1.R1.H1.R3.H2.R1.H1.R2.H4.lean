import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
A 24-point 4-AP-free selection on 45 sites has one of two supports. Split it
by parity and match incompatible moving sites. An occupied matching edge
contributes one endpoint. Each recursive insertion is checked against the
positive-step progressions on the physical board. The final two programs
use the extremal supports to rule out every 17-point continuation.

The interval, mask, and truth-column lemmas use the W128 and W382
formalizations. The embedded programs are replayable using integer arithmetic
in the accompanying research repository.
-/

namespace OMA.Erdos142Physical

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

/-- Counting chosen positions over adjacent half-open intervals adds their counts. -/
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

def backwards (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem backwards_free {s : Nat → Bool} (free : Free s 90) : Free (backwards s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [backwards,e2] using p2)
    (by simpa only [backwards,e1] using p1)
    (by simpa only [backwards,e0] using p0)

theorem backwards_count (s : Nat → Bool) (i n : Nat) (within : i+n≤90) :
    count (backwards s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

end FourTermInterval

namespace FourAP90

/-- A canonical progression-free set cannot contain all terms of a positive-step progression.
The finite-image proof is the forward direction of mucoucah's canonical R40 apFree_iff. -/
theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

end FourAP90

namespace FourAP90

/-- The Boolean function at index i records whether i+1 belongs to the set. -/
def selected (T : Finset ℕ) (i : ℕ) : Bool := decide (i+1 ∈ T)

theorem selected_free {T : Finset ℕ} (h : (T : Set ℕ).IsAPOfLengthFree 4) (n : ℕ) :
    FourTermInterval.Free (selected T) n := by
  intro a d hd _ h0 h1 h2 h3
  simp only [selected, decide_eq_true_eq] at h0 h1 h2 h3
  apply no_terms (S := T) (k := 4) (a := a+1) h (by decide) hd
  intro t ht
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · simpa using h0
  · have e : a+1+1*d = a+d+1 := by omega
    rwa [e]
  · have e : a+1+2*d = a+2*d+1 := by omega
    rwa [e]
  · have e : a+1+3*d = a+3*d+1 := by omega
    rwa [e]

theorem window_count (T : Finset ℕ) (i n : ℕ) :
    FourTermInterval.count (selected T) i n =
      (T.filter fun x => i < x ∧ x ≤ i+n).card := by
  induction n generalizing i with
  | zero =>
    rw [FourTermInterval.count]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    omega
  | succ n ih =>
    let R := T.filter fun x => i+1 < x ∧ x ≤ (i+1)+n
    have nextcount : FourTermInterval.count (selected T) (i+1) n = R.card := ih (i+1)
    have fresh : i+1 ∉ R := by simp [R]
    rw [FourTermInterval.count, nextcount]
    by_cases member : i+1 ∈ T
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = insert (i+1) R := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          by_cases eq : x = i+1
          · exact Or.inl eq
          · exact Or.inr ⟨hx, by omega, by omega⟩
        · rintro (rfl | ⟨hx, hlo, hhi⟩)
          · exact ⟨member, by omega, by omega⟩
          · exact ⟨hx, by omega, by omega⟩
      rw [decomp, Finset.card_insert_of_notMem fresh]
      simp [selected, member, Nat.add_comm]
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = R := by
        ext x
        simp only [Finset.mem_filter, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          have ne : x ≠ i+1 := fun e => member (e ▸ hx)
          exact ⟨hx, by omega, by omega⟩
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by omega, by omega⟩
      rw [decomp]
      simp [selected, member]


theorem half_counts {T : Finset ℕ} (inside : T ⊆ Finset.Icc 1 90) :
    FourTermInterval.count (selected T) 0 45 = (T.filter (fun i => i ≤ 45)).card ∧
    FourTermInterval.count (selected T) 45 45 = (T.filter (fun i => ¬ i ≤ 45)).card := by
  constructor <;> rw [window_count] <;> apply congrArg Finset.card <;> ext j
  all_goals
    simp only [Finset.mem_filter]
    constructor <;> intro h
    · exact ⟨h.1, by omega⟩
    · have bounds := Finset.mem_Icc.mp (inside h.1)
      exact ⟨h.1, by omega, by omega⟩
end FourAP90
end OMA.Erdos142Physical

namespace OMA.Erdos142Dense24

open OMA.Erdos142Physical.FourTermInterval

/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose

theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

/-- Search every subset which could still reach the requested size. -/
def search : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1, i, prior, need+1 =>
    decide (need ≤ left) &&
      ((allowed prior i && search left (i+1) (i::prior) need) ||
       search left (i+1) prior (need+1))

theorem search_complete {chosen : Nat → Bool} {n : Nat} (free : Free chosen n)
    (left i : Nat) (prior : List Nat) (need : Nat) (hi : i+left ≤ n)
    (hp : ∀ y ∈ prior, chosen y = true) (hn : need ≤ count chosen i left) :
    search left i prior need = true := by
  induction left generalizing i prior need with
  | zero =>
    have h : need = 0 := by simpa [count] using hn
    simp [h, search]
  | succ left ih =>
    cases need with
    | zero => simp [search]
    | succ k =>
      have bound := count_le chosen i (left+1)
      have enough : k ≤ left := by omega
      simp only [search, enough, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      cases hc : chosen i with
      | false =>
        right
        apply ih (i+1) prior (k+1) (by omega) hp
        simpa [count, hc] using hn
      | true =>
        left
        refine ⟨allowed_of_free free (by omega) hc hp, ?_⟩
        apply ih (i+1) (i::prior) k (by omega)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hc
          · exact hp y hmem
        · simp only [count, hc, if_true] at hn
          omega

theorem upper_of_search {n k : Nat} (checked : search n 0 [] (k+1) = false)
    {chosen : Nat → Bool} (free : Free chosen n) : count chosen 0 n ≤ k := by
  by_cases h : count chosen 0 n ≤ k
  · exact h
  exfalso
  have impossible := search_complete free n 0 [] (k+1) (by omega) (by simp) (by omega)
  simp [checked] at impossible


/-- Little-endian encoding of a translated binary selection. -/
def mask (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + 2 * mask s (i+1) n

theorem mask_testBit (s : Nat → Bool) (i n j : Nat) (hj : j < n) :
    (mask s i n).testBit j = s (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases e : s i <;> simp [mask, e, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, mask]
      have eq : ((if s i = true then 1 else 0) + 2 * mask s (i+1) n)/2 = mask s (i+1) n := by
        split <;> omega
      rw [eq, ih (i+1) j (by omega)]
      congr 1
      omega


def part (s : Nat → Bool) (b i : Nat) : Bool := s (2*i+b)

/-- On an interval starting at 2i and containing 2n positions, the two residue
counts add to the original count. -/
theorem count_split (s : Nat → Bool) (i n : Nat) :
    count s (2*i) (2*n) = count (part s 0) i n + count (part s 1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (if s (2*i) then 1 else 0) + ((if s (2*i+1) then 1 else 0) +
      count s (2*i+1+1) (2*n)) = ((if s (2*i) then 1 else 0) + count (part s 0) (i+1) n) +
      ((if s (2*i+1) then 1 else 0) + count (part s 1) (i+1) n)
    rw [show 2*i+1+1 = 2*(i+1) by omega, ih (i+1)]
    omega


/-- Concatenate two Boolean truth tables, keeping exactly k entries of the first. -/
def append (lo hi k : Nat) : Nat := (lo % 2^k) ||| (hi <<< k)

theorem append_get (lo hi k i : Nat) :
    (append lo hi k).testBit i = if i < k then lo.testBit i else hi.testBit (i-k) := by
  by_cases h : i < k
  · have ge : ¬ i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]
  · have ge : i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]

/-- Column j, as an integer bitset, for all binary words of width n in numerical order. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
      if j = n then append 0 (2^(2^n)-1) (2^n)
      else let c := column n j; append c c (2^n)

private theorem remove_top_bit {n i j : Nat} (lo : 2^n ≤ i) (hi : i < 2^(n+1))
    (lowerIndex : j < n) : i.testBit j = (i-2^n).testBit j := by
  have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
  have small : i-2^n < 2^n := by omega
  have word : i = (i - 2^n) ||| 2^n := by
    rw [Nat.or_two_pow_eq_add_of_lt small]
    omega
  have diff : n ≠ j := by omega
  have bit := congrArg (fun m : Nat => m.testBit j) word
  simpa only [Nat.testBit_or, Nat.testBit_two_pow, diff, decide_false, Bool.or_false] using bit

theorem column_get (n j i : Nat) (hj : j < n) (inside : i < 2^n) :
    (column n j).testBit i = i.testBit j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    by_cases top : j = n
    · subst j
      rw [column, if_pos rfl, append_get]
      by_cases low : i < 2^n
      · simp [low, Nat.testBit_lt_two_pow low]
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        simp [low, Nat.testBit_two_pow_sub_one, upper,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge inside]
    · have hj' : j < n := by omega
      rw [column, if_neg top, append_get]
      by_cases low : i < 2^n
      · simpa only [if_pos low] using ih j i hj' low
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        rw [if_neg low, ih j _ hj' upper, remove_top_bit ge inside hj']

/-- Add a Boolean column to all candidate populations simultaneously. Each
list entry is the same binary digit across the entire set of candidates. -/
def increment (c : Nat) : List Nat → List Nat
  | [] => [c]
  | x :: xs => (x ^^^ c) :: increment (x &&& c) xs

def value (i : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x.testBit i then 1 else 0) + 2*value i xs

theorem value_increment (i c : Nat) (xs : List Nat) :
    value i (increment c xs) = value i xs + (if c.testBit i then 1 else 0) := by
  induction xs generalizing c with
  | nil => simp [increment, value]
  | cons x xs ih =>
    simp only [increment, value, ih, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases c.testBit i <;> simp <;> omega

def populations : List Nat → List Nat
  | [] => []
  | c :: cs => increment c (populations cs)

theorem population_at (i : Nat) (cs : List Nat) :
    value i (populations cs) = cs.countP (fun c => c.testBit i) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [populations, value_increment, ih, List.countP_cons]


/-- Retain precisely the population k within a set of candidate entries. -/
def select (domain : Nat) : List Nat → Nat → Nat
  | [], k => if k = 0 then domain else 0
  | x :: xs, k =>
      let tail := select domain xs (k / 2)
      if k % 2 = 1 then tail &&& x else tail ^^^ (tail &&& x)

theorem select_keeps {domain entry : Nat} (member : domain.testBit entry = true)
    (digits : List Nat) (k : Nat) (eq : value entry digits = k) :
    (select domain digits k).testBit entry = true := by
  induction digits generalizing k with
  | nil =>
    have : k = 0 := eq.symm
    simpa [select, this] using member
  | cons x xs ih =>
    cases h : x.testBit entry
    · have kv : 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 ≠ 1 := by omega
      simp [select, parity, Nat.testBit_xor, Nat.testBit_and, ih _ cut, h]
    · have kv : 1 + 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 = 1 := by omega
      simp [select, parity, Nat.testBit_and, ih _ cut, h]

theorem mask_bounded (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => simp [mask]
  | succ n ih =>
    have smaller := ih (a+1)
    rw [Nat.pow_succ]
    cases head : s a <;> simp [mask, head] <;> omega

theorem column_agrees (s : Nat → Bool) (n j : Nat) (hj : j < n) :
    (column n j).testBit (mask s 0 n) = s j := by
  rw [column_get _ _ _ hj (mask_bounded _ _ _)]
  simpa only [Nat.zero_add] using mask_testBit s 0 n j hj

private theorem count_columns (s : Nat → Bool) (n a b : Nat) (room : a+b ≤ n) :
    ((List.range' a b).map (column n)).countP (fun c => c.testBit (mask s 0 n)) = count s a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have here : a < n := by omega
    have rest := ih (a+1) (by omega)
    simp only [List.range'_succ, List.map_cons, List.countP_cons, count, rest, column_agrees s n a here]
    omega

def legalAP (n : Nat) (r : Nat × Nat) : Bool := decide (0 < r.2 ∧ r.1+3*r.2 < n)

def blockers (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,d) :: rs =>
      (((column n a &&& column n (a+d)) &&& column n (a+2*d)) &&& column n (a+3*d))
        ||| blockers n rs

theorem valid_rows_clear {s : Nat → Bool} {n : Nat} (hf : Free s n) (rs : List (Nat × Nat))
    (legal : ∀ r ∈ rs, legalAP n r = true) : (blockers n rs).testBit (mask s 0 n) = false := by
  induction rs with
  | nil => simp [blockers]
  | cons r rs ih =>
    rcases r with ⟨a,d⟩
    have tail := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    obtain ⟨pos, last⟩ := of_decide_eq_true (legal (a,d) (by simp))
    simp only [blockers, Nat.testBit_or, Nat.testBit_and, tail, Bool.or_false,
      column_agrees s n a (by omega), column_agrees s n (a+d) (by omega),
      column_agrees s n (a+2*d) (by omega), column_agrees s n (a+3*d) last]
    apply Bool.eq_false_iff.mpr
    intro all
    obtain ⟨⟨⟨p,q⟩,r⟩,t⟩ := by simpa only [Bool.and_eq_true] using all
    exact hf a d pos last p q r t

def apRows (n : Nat) :=
  ((List.range n).flatMap (fun a => (List.range n).map (fun d => (a,d)))).filter (legalAP n)

def validMasks (n k : Nat) : Nat :=
  let domain := 2^(2^n)-1
  let counts := populations ((List.range' 0 n).map (column n))
  let selected := select domain counts k
  selected ^^^ (selected &&& blockers n (apRows n))

theorem valid_member {s : Nat → Bool} {n k : Nat} (hf : Free s n) (counted : count s 0 n = k) :
    (validMasks n k).testBit (mask s 0 n) = true := by
  have dom : (2^(2^n)-1).testBit (mask s 0 n) = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using mask_bounded s 0 n
  have cardinal := (population_at (mask s 0 n) ((List.range' 0 n).map (column n))).trans
    ((count_columns s n 0 n (by omega)).trans counted)
  have selected := select_keeps dom _ k cardinal
  have clear := valid_rows_clear hf (apRows n) (fun _ h => (List.mem_filter.mp h).2)
  simp [validMasks, Nat.testBit_xor, Nat.testBit_and, selected, clear]


theorem restricted {s : Nat → Bool} (free : Free s 45) (p n : Nat)
    (fits : ∀ j < n, 2*j+p < 45) : Free (part s p) n := by
  intro a d pos last h0 h1 h2 h3
  have room := fits _ last
  unfold part at h0 h1 h2 h3
  apply free (2*a+p) (2*d) (by omega) (by omega) h0
  · rwa [show 2*a+p+2*d = 2*(a+d)+p by omega]
  · rwa [show 2*a+p+2*(2*d) = 2*(a+2*d)+p by omega]
  · rwa [show 2*a+p+3*(2*d) = 2*(a+3*d)+p by omega]

theorem count_halves (s : Nat → Bool) :
    count s 0 45 = count (part s 0) 0 23 + count (part s 1) 0 22 := by
  have even : count s 0 44 = count (part s 0) 0 22 + count (part s 1) 0 22 :=
    count_split s 0 22
  have total := count_append s 0 44 1
  change count s 0 45 = count s 0 44 + ((if s 44 then 1 else 0) + 0) at total
  have added := count_append (part s 0) 0 22 1
  change count (part s 0) 0 23 = count (part s 0) 0 22 + ((if s 44 then 1 else 0) + 0) at added
  omega

/-- Points already included in the partial board, with their interval bounds. -/
def Known (s : Nat → Bool) (n word : Nat) : Prop :=
  ∀ i, word.testBit i = true → i < n ∧ s i = true

def aligned (w d : Nat) :=
  ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def clean (n w : Nat) : Bool :=
  (List.range' 1 ((n-1)/3)).all (fun d => aligned w d == 0)

theorem clean_of_known {n w : Nat} {s : Nat → Bool} (free : Free s n) (known : Known s n w) :
    clean n w = true := by
  apply List.all_eq_true.mpr
  intro d member
  have positive := (List.mem_range'_1.mp member).1
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  have shift (v j : Nat) : (v >>> j).testBit i = v.testBit (i+j) := by
    simp [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [aligned,Nat.testBit_and,shift,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := bad
  exact free i d (by omega) (known _ t).1 (known _ x).2 (known _ y).2
    (known _ z).2 (known _ t).2

theorem extend_known {s : Nat → Bool} {n w j : Nat}
    (known : Known s n w) (fits : j < n) (on : s j = true) : Known s n (w ||| 2^j) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | eq
  · exact known _ old
  · subst i
    exact ⟨fits,on⟩

def sites (code : Nat) : List Nat :=
  let a := code/32
  let d := code%32
  [a,a+d,a+2*d,a+3*d]

def residue (w c : Nat) := (sites c).filter (fun x => !w.testBit x)

def group (w code : Nat) : List Nat :=
  if 4096 ≤ code then [code-4096] else residue w code

def validGroup (n w code : Nat) : Bool :=
  if 4096 ≤ code then decide (code-4096<n)
  else decide (0<code%32 ∧ code/32+3*(code%32)<n ∧ (residue w code).length=2)

private theorem drop_one {s : Nat → Bool} {i : Nat} (xs : List Nat)
    (member : i ∈ xs) (off : s i = false) : xs.countP s < xs.length := by
  have upper : xs.countP s ≤ xs.length := List.countP_le_length
  by_contra h
  have equal : xs.countP s = xs.length := by omega
  have selected : s i = true := List.countP_eq_length.mp equal i member
  exact Bool.noConfusion (off.symm.trans selected)

theorem group_capacity {n w : Nat} {s : Nat → Bool} (free : Free s n)
    (fixed : Known s n w) {c : Nat} (valid : validGroup n w c = true) :
    (group w c).countP s ≤ 1 := by
  by_cases single : 4096 ≤ c
  · simp only [group,if_pos single,List.countP_cons,List.countP_nil]
    cases s (c-4096) <;> decide
  · have facts : 0<c%32 ∧ c/32+3*(c%32)<n ∧ (residue w c).length=2 := by
      simpa only [validGroup,if_neg single,decide_eq_true_eq] using valid
    have omission : ∃ i ∈ residue w c, s i = false := by
      by_contra! none
      have on (i : Nat) (member : i ∈ sites c) : s i = true := by
        cases hit : w.testBit i with
        | true => exact (fixed _ hit).2
        | false =>
          have inside : i ∈ residue w c := List.mem_filter.mpr ⟨member,by simp [hit]⟩
          cases h : s i with
          | true => rfl
          | false => exact False.elim (by simpa [h] using none i inside)
      exact free (c/32) (c%32) facts.1 facts.2.1
        (on _ (by simp [sites])) (on _ (by simp [sites])) (on _ (by simp [sites])) (on _ (by simp [sites]))
    obtain ⟨i,mem,off⟩ := omission
    have less := drop_one (residue w c) mem off
    simp only [group,if_neg single]
    omega

def slots (s : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | g::gs => g.countP s + slots s gs

theorem slots_flat (s : Nat → Bool) (gs : List (List Nat)) :
    slots s gs = (gs.flatten).countP s := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [slots,List.flatten_cons,List.countP_append,ih]

theorem slots_length (s : Nat → Bool) (gs : List (List Nat))
    (capacity : ∀ g ∈ gs, g.countP s ≤ 1) : slots s gs ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have next := ih (fun t ht => capacity t (List.mem_cons_of_mem g ht))
    have head := capacity g (by simp)
    simp only [slots,List.length_cons]
    omega

/-- A matching edge supplies two exclusive choices. A singleton supplies one.
The count assumption skips a group only when the remaining groups can still
contain the requested population. Every insertion is tested on physical sites. -/
def traverse (n : Nat) (accept : Nat → Bool) : List (List Nat) → Nat → Nat → Bool
  | _, 0, w => accept w
  | [], _+1, _ => true
  | g::gs, k+1, w =>
    decide (gs.length < k) ||
    ((decide (gs.length = k) || traverse n accept gs (k+1) w) &&
     g.all (fun j => let v := w ||| 2^j; !clean n v || traverse n accept gs k v))

theorem traverse_sound {n : Nat} {s : Nat → Bool} (free : Free s n)
    (accept : Nat → Bool) (gs : List (List Nat)) (k w : Nat) (known : Known s n w)
    (capacity : ∀ g ∈ gs, g.countP s ≤ 1)
    (inside : ∀ g ∈ gs, ∀ i ∈ g, i < n)
    (enough : k ≤ slots s gs) (passed : traverse n accept gs k w = true) :
    ∃ v, Known s n v ∧ accept v = true := by
  induction gs generalizing k w with
  | nil =>
    have zero : k=0 := by simpa only [slots,Nat.le_zero] using enough
    subst k
    exact ⟨w,known,passed⟩
  | cons g gs ih =>
    cases k with
    | zero => exact ⟨w,known,passed⟩
    | succ k =>
      have small := capacity g (by simp)
      have remaining (x : List Nat) (hx : x ∈ gs) := capacity x (List.mem_cons_of_mem g hx)
      have within (x : List Nat) (hx : x ∈ gs) := inside x (List.mem_cons_of_mem g hx)
      have tailSize := slots_length s gs remaining
      simp only [slots] at enough
      have fits : ¬ gs.length < k := by omega
      simp only [traverse, fits, decide_false, Bool.false_or, Bool.and_eq_true] at passed
      by_cases any : ∃ j ∈ g, s j = true
      · obtain ⟨j,member,on⟩ := any
        have picked := extend_known known (inside g (by simp) j member) on
        have choice := List.all_eq_true.mp passed.2 j member
        have next : traverse n accept gs k (w ||| 2^j) = true := by
          simpa only [clean_of_known free picked, Bool.not_true, Bool.false_or] using choice
        exact ih k _ picked remaining within (by omega) next
      · have empty : g.countP s = 0 := by
          apply List.countP_eq_zero.mpr
          intro j h
          exact fun yes => any ⟨j,h,yes⟩
        have more : ¬ gs.length = k := by omega
        have next : traverse n accept gs (k+1) w = true := by
          simpa only [more,decide_false,Bool.false_or] using passed.1
        exact ih (k+1) _ known remaining within (by omega) next

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,word => if word=0 then [] else word%8192 :: digits fuel (word/8192)

def evaluate (n fixed target : Nat) (positions : List Nat) (accept : Nat → Bool) (program : Nat) :=
  let cs := digits 90 program
  let gs := cs.map (group fixed)
  cs.all (validGroup n fixed) && decide (gs.flatten.Perm positions) &&
    traverse n accept gs target fixed

theorem evaluate_sound {s : Nat → Bool} {n fixed target : Nat} (free : Free s n)
    (known : Known s n fixed) {positions : List Nat} (inside : ∀ i ∈ positions, i<n)
    (enough : target ≤ positions.countP s) {accept : Nat → Bool} {program : Nat}
    (ok : evaluate n fixed target positions accept program = true) :
    ∃ v, Known s n v ∧ accept v = true := by
  let cs := digits 90 program
  let gs := cs.map (group fixed)
  change ((cs.all (validGroup n fixed) && decide (gs.flatten.Perm positions)) &&
    traverse n accept gs target fixed) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  apply traverse_sound free accept gs target fixed known _ _ _ ok.2
  · intro g member
    obtain ⟨c,belongs,rfl⟩ := List.mem_map.mp member
    exact group_capacity free known (List.all_eq_true.mp ok.1.1 c belongs)
  · intro g member i hit
    exact inside _ (ok.1.2.mem_iff.mp (List.mem_flatten.mpr ⟨g,member,hit⟩))
  · rw [slots_flat, List.Perm.countP_eq s ok.1.2]
    exact enough

def indexed (p start n : Nat) := (List.range' start n).map (fun j => 2*j+p)

theorem indexed_count (s : Nat → Bool) (p start n : Nat) :
    (indexed p start n).countP s = count (part s p) start n := by
  induction n generalizing start with
  | zero => simp [indexed,count]
  | succ n ih =>
    simp only [indexed,List.range'_succ,List.map_cons,List.countP_cons,count,part]
    change (indexed p (start+1) n).countP s + (if s (2*start+p) then 1 else 0) =
      (if s (2*start+p) then 1 else 0) + count (part s p) (start+1) n
    rw [ih]
    exact Nat.add_comm _ _

theorem natural_count (s : Nat → Bool) (start n : Nat) :
    (List.range' start n).countP s = count s start n := by
  induction n generalizing start with
  | zero => simp [count]
  | succ n ih =>
    simp only [List.range'_succ,List.countP_cons,count,ih]
    exact Nat.add_comm _ _

def spread (word p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if word.testBit n then spread word p n ||| 2^(2*n+p) else spread word p n

theorem spread_support {s : Nat → Bool} {word p : Nat} (n length : Nat)
    (points : ∀ j < length, word.testBit j = true → 2*j+p<n ∧ s (2*j+p)=true) :
    Known s n (spread word p length) := by
  induction length with
  | zero => intro i h; simp [spread] at h
  | succ length ih =>
    have earlier := ih (fun j room h => points j (by omega) h)
    cases bit : word.testBit length with
    | false => simpa only [spread,bit,Bool.false_eq_true,if_false] using earlier
    | true =>
      have h := points length (by omega) bit
      simpa only [spread,bit,if_true] using extend_known earlier h.1 h.2

def shape (w : Nat) := decide (w = 31804531573431 ∨ w = 32608170874599)

def Classified (s : Nat → Bool) :=
  Known s 45 31804531573431 ∨ Known s 45 32608170874599

structure Profile where
  word : Nat
  program : Nat

def Profile.accepts (p t : Nat) (r : Profile) : Bool :=
  evaluate 45 (spread r.word p (23-p)) t (indexed (1-p) 0 (22+p)) shape r.program

theorem profile_classifies {s : Nat → Bool} (free : Free s 45) {p t : Nat} (parity : p ≤ 1)
    {r : Profile} (actual : mask (part s p) 0 (23-p) = r.word)
    (enough : t ≤ count (part s (1-p)) 0 (22+p)) (ok : r.accepts p t = true) : Classified s := by
  have seed : Known s 45 (spread r.word p (23-p)) := by
    apply spread_support
    intro j within bit
    have src := mask_testBit (part s p) 0 (23-p) j within
    rw [actual, Nat.zero_add] at src
    exact ⟨by omega,src.symm.trans bit⟩
  have inside (i : Nat) (mem : i ∈ indexed (1-p) 0 (22+p)) : i < 45 := by
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp mem
    have range := List.mem_range'_1.mp belongs
    omega
  obtain ⟨w,known,allowed⟩ := evaluate_sound free seed inside
    (by simpa only [indexed_count] using enough) ok
  rcases of_decide_eq_true allowed with first | second
  · exact Or.inl (first ▸ known)
  · exact Or.inr (second ▸ known)

namespace SparseEnumeration

/-- A finite bitset supported at positions greater than or equal to its offset. -/
structure Piece where
  offset : Nat
  bits : Nat

def Piece.merge (a b : Piece) : Piece :=
  if a.offset ≤ b.offset then ⟨a.offset, a.bits ||| (b.bits <<< (b.offset-a.offset))⟩
  else ⟨b.offset, b.bits ||| (a.bits <<< (a.offset-b.offset))⟩

def Supported (ws : List Nat) (a : Piece) : Prop :=
  ∀ j, a.bits.testBit j = true → a.offset+j ∈ ws

theorem merge_supported {ws : List Nat} {a b : Piece} (ha : Supported ws a) (hb : Supported ws b) :
    Supported ws (a.merge b) := by
  intro j h
  have aux (x y : Piece) (hx : Supported ws x) (hy : Supported ws y) (order : x.offset ≤ y.offset)
      (hit : (x.bits ||| (y.bits <<< (y.offset-x.offset))).testBit j = true) : x.offset+j ∈ ws := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | shifted
    · exact hx _ first
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at shifted
      have point := hy _ shifted.2
      rwa [show y.offset+(j-(y.offset-x.offset)) = x.offset+j by omega] at point
  by_cases order : a.offset ≤ b.offset
  · simp only [Piece.merge,if_pos order] at h ⊢
    exact aux a b ha hb order h
  · simp only [Piece.merge,if_neg order] at h ⊢
    exact aux b a hb ha (by omega) h

def pairs : List Piece → List Piece
  | [] => []
  | [a] => [a]
  | a::b::rest => a.merge b :: pairs rest

theorem pairs_supported {ws : List Nat} : ∀ xs, (∀ x ∈ xs, Supported ws x) →
    ∀ x ∈ pairs xs, Supported ws x
  | [], _, x, h => by simp [pairs] at h
  | [a], hs, x, h => by simpa only [pairs] using hs x h
  | a::b::rest, hs, x, h => by
    simp only [pairs,List.mem_cons] at h
    rcases h with rfl | found
    · exact merge_supported (hs _ (by simp)) (hs _ (by simp))
    · exact pairs_supported rest (fun y hy => hs y (by simp [hy])) x found

def collect : Nat → List Piece → Piece
  | 0, _ => ⟨0,0⟩
  | _+1, [] => ⟨0,0⟩
  | _+1, [x] => x
  | fuel+1, a::b::rest => collect fuel (pairs (a::b::rest))

theorem collect_supported {ws : List Nat} : ∀ fuel xs, (∀ x ∈ xs, Supported ws x) →
    Supported ws (collect fuel xs) := by
  intro fuel
  induction fuel with
  | zero => intro xs _ j h; simp [collect] at h
  | succ fuel ih =>
    intro xs hs
    cases xs with
    | nil => intro j h; simp [collect] at h
    | cons a rest =>
      cases rest with
      | nil => exact hs a (by simp)
      | cons b rest => exact ih _ (pairs_supported _ hs)

def sparseListed (ws : List Nat) : Nat :=
  let p := collect ws.length (ws.map fun w => ⟨w,1⟩)
  p.bits <<< p.offset

theorem mem_of_sparse {w : Nat} (ws : List Nat) (hit : (sparseListed ws).testBit w = true) : w ∈ ws := by
  let xs : List Piece := ws.map fun u => ⟨u,1⟩
  let p := collect ws.length xs
  have safe : Supported ws p := collect_supported _ _ (by
    intro x hx
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hx
    intro j bit
    change (1 : Nat).testBit j = true at bit
    have atZero : (0 : Nat) = j := by
      rw [show (1 : Nat) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      omega
    subst j
    simpa using mem)
  change (p.bits <<< p.offset).testBit w = true at hit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  have mem := safe _ hit.2
  rwa [show p.offset+(w-p.offset)=w by omega] at mem

end SparseEnumeration

def Family (p t : Nat) (rows : List Profile) : Prop := ∀ r ∈ rows, r.accepts p t = true

theorem appendFamilies {p t : Nat} {a b : List Profile} (left : Family p t a) (right : Family p t b) :
    Family p t (a++b) := by
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · exact left r h
  · exact right r h

theorem family_classifies {s : Nat → Bool} (free : Free s 45) (p k t : Nat) (parity : p≤1)
    (rows : List Profile) (complete : validMasks (23-p) k = SparseEnumeration.sparseListed (rows.map Profile.word))
    (safe : Family p t rows) (size : count (part s p) 0 (23-p) = k)
    (enough : t ≤ count (part s (1-p)) 0 (22+p)) : Classified s := by
  have half := restricted free p (23-p) (fun j inside => by omega)
  have member := valid_member half size
  rw [complete] at member
  obtain ⟨r,mem,word⟩ := List.mem_map.mp (SparseEnumeration.mem_of_sparse _ member)
  exact profile_classifies free parity word.symm enough (safe r mem)

private def even13Part000 : List Profile := [
  ⟨1423543, 0x42960e1006842c58a0a90058c9420e147⟩,
  ⟨1803191, 0x52c05a4010858194086247070881c7421c1⟩,
  ⟨1805115, 0x52c94202508581941563a31e0811c3c20e9⟩,
  ⟨1808951, 0x10494210b046809c2020eb1928c0c542089⟩,
  ⟨1808955, 0xc2160430a5809c48e40116283ac20a147⟩,
  ⟨1934263, 0x4296461085810c48e0e11d08d8c382105⟩,
  ⟨1936187, 0x429610b021891c7820c11d18b143c2105⟩,
  ⟨1942453, 0xb411a06b1e1828c8c210b07088145c61a1⟩,
  ⟨1947703, 0x1041c210b046809c01a00b1628c945423a1⟩,
  ⟨1947707, 0x28400614b085809c01a00b1628c945c6147⟩,
  ⟨2574135, 0x10404614b026900448e36502484ac402105⟩,
  ⟨2574139, 0x28409a003104832c0522a71b281247c2105⟩,
  ⟨2575927, 0x10458e04d12380a42020831538e0c48a225⟩,
  ⟨2575931, 0x41422c7065813454e00b0958b1420a263⟩,
  ⟨2581815, 0x429604302680341c21090a48f84506321⟩,
  ⟨2583607, 0x41c214b021803409a4010a488945062c3⟩,
  ⟨2583611, 0x408600d0608b1c09a401162888c4c62a5⟩,
  ⟨2839399, 0x10404614b026848448e36502589144ca147⟩,
  ⟨2847079, 0x409a12110480341560450a48b94686205⟩,
  ⟨2847083, 0x13429602b00682ac0ce1211c183a4686187⟩,
  ⟨2847085, 0x100c006081015882401a365062832428e265⟩,
  ⟨2847086, 0x8409a08106588242421490258b9440a341⟩,
  ⟨2944279, 0x8034156109163822c256165172880e053007⟩,
  ⟨2982839, 0x429610b1238e8c7820e11b282a42061a1⟩,
  ⟨2991029, 0x8c2963c3035842c15610110384247421a1⟩,
  ⟨2999143, 0x10404608d026891c54e1490a08e0408e363⟩,
  ⟨3001623, 0x82340863c315384ac40e1a30f28d86053007⟩,
  ⟨3001627, 0x41420cb026918458e12b005831c502203⟩,
  ⟨3001629, 0x18404e0c1085832c58e0c51428b145ca089⟩,
  ⟨3026157, 0x18458e28722080ac01a00b072821454a145⟩,
  ⟨3038263, 0x1049020e116381340522a7005869c28e2c1⟩,
  ⟨3038267, 0x40860c1163832c09a2a71c1831c5ca263⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part000Safe : Family 0 11 even13Part000 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part001 : List Profile := [
  ⟨3040567, 0x4846209026810c2120470a4820c40a341⟩,
  ⟨3042359, 0x1040462c7006813421200b0958524502321⟩,
  ⟨3042363, 0x470a043060832c09a2a71c1831c506263⟩,
  ⟨3044407, 0x470a043026820c60a2a70a484ac446301⟩,
  ⟨3044411, 0xe1405204306081340ce3051538e0c18e2e1⟩,
  ⟨3258551, 0x42960e1006842c15200b1928b1420e147⟩,
  ⟨3267127, 0x10404608d026891c29200b1538024702105⟩,
  ⟨3353915, 0x441228700680141823e31a1899c4460c5⟩,
  ⟨3360571, 0x2840060cb02680a44122a71f08d94092105⟩,
  ⟨3368251, 0xc04a0a1026882401a1091338d94506205⟩,
  ⟨3368299, 0x419614b026829c1d23431b28f8408e141⟩,
  ⟨3376055, 0x52c80202d036842c0862471f18384382105⟩,
  ⟨3378071, 0x48020070218234216247162811c7421a1⟩,
  ⟨3381815, 0x10421608d013840448e0eb0258f8c542303⟩,
  ⟨3383735, 0x10405a209006842c68608b0038f04206047⟩,
  ⟨3383771, 0x824142025006842c6ca069084830c7822e3⟩,
  ⟨3387611, 0x110c0060a101586242161090b08c041923a1⟩,
  ⟨3388507, 0x48860a1006842c21212b02483245462e1⟩,
  ⟨3452359, 0x10405a2c71a28a1440e00b0c4811410a181⟩,
  ⟨3487927, 0x48462c7021872400e04b045821428e301⟩,
  ⟨3507127, 0x42963c30858d9400a3250708e84206105⟩,
  ⟨3509143, 0x400e3c3046810c216325162811c112107⟩,
  ⟨3514807, 0x10405a14b1e1842c64a101103820c3823a1⟩,
  ⟨3515287, 0x10411a02d08580341160eb1928f042ca047⟩,
  ⟨3515317, 0xb40da08d002842c1c22070068c94782165⟩,
  ⟨3516183, 0x408608d006842c1160eb1b18a1408e205⟩,
  ⟨3516231, 0x411a00d1a2829c1160eb1428d8c08e165⟩,
  ⟨3516599, 0x41c208d085810c01a3250458d8c54a2e3⟩,
  ⟨3516823, 0x10411a02d0038034216325023822c0163a1⟩,
  ⟨3516851, 0x41c214b085803464a005103802c44a3a1⟩,
  ⟨3517719, 0x810c01a2c70458a142562251338a06053007⟩,
  ⟨3550439, 0x458e287210848414e00d0038f8c28a1c3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part001Safe : Family 0 11 even13Part001 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part002 : List Profile := [
  ⟨3550445, 0x1840462c7220908c50e12b0e1898428a141⟩,
  ⟨3550663, 0x450e209210829c01a08b00384ac0921c3⟩,
  ⟨3557179, 0x28441200306581340522a71c189140920c7⟩,
  ⟨3561015, 0x110c082023182908409a087004851c20a241⟩,
  ⟨3561019, 0x488604306581341d62450258c8c012241⟩,
  ⟨3568695, 0x104046443006813454e049095899c446301⟩,
  ⟨3568699, 0x110c086029060819c09a3052108a945c20c7⟩,
  ⟨3572663, 0xf0c05a10b02181b411a3e30038c9408e1a1⟩,
  ⟨3574643, 0x458e189085801464a2071b1840408a1a9⟩,
  ⟨3574679, 0xf0c08602d003842c11a3e3032811c64a107⟩,
  ⟨3575239, 0x10450e02b0c4908411a3e304283a42c21e7⟩,
  ⟨3575495, 0x1040562c71438f8c31200b142821408a181⟩,
  ⟨3580343, 0x110c05a06d1e1842c00a047192840c106205⟩,
  ⟨3581383, 0x10450e44104680ac31204909583a430e181⟩,
  ⟨3588979, 0x10c41204d0c480ac0ca4210758e0c012201⟩,
  ⟨3596659, 0xac09a04310483840d200d0848e0c682187⟩,
  ⟨3605431, 0x1042961c901690047c624707582142061a1⟩,
  ⟨3606247, 0x1042961c9200891c7c602d0228214092181⟩,
  ⟨3606327, 0x429628720080147c6247070812420a201⟩,
  ⟨3606331, 0x9429606d2008a1c00a2471f1830420a201⟩,
  ⟨3606375, 0xac29606d14390047c60051238484106201⟩,
  ⟨3606382, 0xac29628703190047c624705283ac402141⟩,
  ⟨3607355, 0x138404a14b036900400a3e3074802420a201⟩,
  ⟨3607447, 0x1048461c9220801c58e027004840c112203⟩,
  ⟨3607451, 0x2848461c92208b1c04e06b0628024352201⟩,
  ⟨3607453, 0x1843922c7016900400e2471f182142061a1⟩,
  ⟨3607867, 0x49c214b02190047c60470718894406107⟩,
  ⟨3607965, 0x108c1024410e4809c0da209095840c4c20c7⟩,
  ⟨3607993, 0x108c0da4410e48284296027095840c4060c7⟩,
  ⟨3608119, 0x8c58e2472008a1c0ca0050808f8c502221⟩,
  ⟨3608123, 0xc296027021891c8022871f183ac442105⟩,
  ⟨3608221, 0x18404e2c70e4891c8020c11f1840c4820c7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part002Safe : Family 0 11 even13Part002 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part003 : List Profile := [
  ⟨3610167, 0x8c296067143891c8020051f1840420a265⟩,
  ⟨3610171, 0x42960431828a1c1824011f18414442145⟩,
  ⟨3610230, 0x10405614b143891c1c23e302588843d2049⟩,
  ⟨3611191, 0x13840820230a591040120870a3899420a1e9⟩,
  ⟨3611195, 0x13841420030a5809c802167162851c20a265⟩,
  ⟨3611291, 0x41421c9163891c7c604b092802c44a1e3⟩,
  ⟨3611703, 0x3840860670a5908c50e0270258f8c582265⟩,
  ⟨3611707, 0x19c08614b060908c50e0270258f8c582265⟩,
  ⟨3611833, 0x1ac88214b211828c39202706086a438a225⟩,
  ⟨3613111, 0xb44121c9036810c01a0e1084822c4ce205⟩,
  ⟨3614007, 0x10404642314388242120470458124286205⟩,
  ⟨3614055, 0x450e14b211848414e3431f1820c446145⟩,
  ⟨3614903, 0x1ac3920e116380340860270848b144ce2a5⟩,
  ⟨3615127, 0x10405a1c9104803400e085084802c7c6107⟩,
  ⟨3615155, 0x3848461c9035809c0862c7162842440a143⟩,
  ⟨3615799, 0x41c20430a58a1c01a1091338f8c28a283⟩,
  ⟨3615803, 0x408614b060803450e1091f1899c28a283⟩,
  ⟨3616023, 0x10404e28707480348822c70958594446267⟩,
  ⟨3616051, 0x40860e12118a1c58e1091f18a0428a143⟩,
  ⟨3617847, 0x42960430708a1c01a4011f1888c4ca145⟩,
  ⟨3617851, 0x42960430608a1c01a3e31338d0c446145⟩,
  ⟨3617902, 0x52c10202b14384840ce4230258f8c28a265⟩,
  ⟨3617910, 0x138429602b033829c8820830958c040921e9⟩,
  ⟨3618871, 0x48860430708d1401a109150899c602107⟩,
  ⟨3618875, 0x10c2960c1033809c68a423162812c582265⟩,
  ⟨3618971, 0x28404e06b006872458e441092802c54a225⟩,
  ⟨3618995, 0x38404e0430358034392441163899c54a225⟩,
  ⟨3619001, 0x28c29600d01381ac1821c91f18d0c44a267⟩,
  ⟨3717483, 0x140404a06d055881c64a189071830c28e187⟩,
  ⟨3726427, 0x4942385021812c09a0450958d84502263⟩,
  ⟨3729755, 0x470a043026881c18200d0848814682203⟩,
  ⟨3730523, 0x470a4a1060813414e2a70d48124446321⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part003Safe : Family 0 11 even13Part003 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part004 : List Profile := [
  ⟨3730715, 0x414238502680342122070958314682203⟩,
  ⟨3730763, 0xe14942025026800c156045142868c40a283⟩,
  ⟨3741415, 0x10404614b0e48d9448e04b09587a438a163⟩,
  ⟨3769271, 0x128429602d1e081b42160430708c94382105⟩,
  ⟨3773111, 0x128429602d002819c2163c108083ac64a105⟩,
  ⟨3775031, 0x4216043070823448e2c502587a45423a1⟩,
  ⟨3777461, 0x128405a14b0368f0415210b0808c941061c1⟩,
  ⟨3778875, 0x494214b002830421600b19288943522e3⟩,
  ⟨3780845, 0x8c0c214b0e4848401a365192851c1921c5⟩,
  ⟨3781301, 0x8c29606705480342161011b287a464a3a1⟩,
  ⟨3782711, 0x1041c210b046809c01a00b1628c945423a1⟩,
  ⟨3782715, 0x28400614b013842c01a00b1628c945c6147⟩,
  ⟨3788059, 0x28470a003012832c09a207153831c406381⟩,
  ⟨3790903, 0x4942043070823409a04b150898c782361⟩,
  ⟨3790907, 0x49420431c2830409604d150898c6c2147⟩,
  ⟨3791399, 0x1040464a1046813401600915386944c6381⟩,
  ⟨3812589, 0x221818405a00b07280342562830a28986053023⟩,
  ⟨3812667, 0x49420a1104842450e00b0958a0420e143⟩,
  ⟨3812715, 0x10480ac0da3e3055811401a0c30c38316053023⟩,
  ⟨3812813, 0x30882405a08b005839401a12b1418986053023⟩,
  ⟨3815787, 0x110c98202b0368014096121074881430a187⟩,
  ⟨3827003, 0xe1404a0a103681341962a71c1811c286321⟩,
  ⟨3827051, 0x48860cb15381341560e9095861c506141⟩,
  ⟨3830123, 0xac15604d033882454e305090838c706187⟩,
  ⟨3830839, 0x104046385153803409a12b0a48124446301⟩,
  ⟨3830843, 0xe140520430608a9c0ce04d0068e0c5c2341⟩,
  ⟨3830875, 0x48860a1153813401a12b024861c446301⟩,
  ⟨3830891, 0xc70a2a7015811414e04d0068e0c092301⟩,
  ⟨3830899, 0xe141c202b0338a9c08604d0068e0c602265⟩,
  ⟨3867575, 0x1042960230e48f847462471b282142061a1⟩,
  ⟨3868391, 0x48861c91238f8474600502284844821a7⟩,
  ⟨3868471, 0x42964011438f8c00a0e11238414402049⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part004Safe : Family 0 11 even13Part004 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part005 : List Profile := [
  ⟨3868475, 0x942964010368f8c50e005123830420a201⟩,
  ⟨3868519, 0xac2964010368a1c7c60051238484106201⟩,
  ⟨3868526, 0xac8020630a58a1c7c624705283ac402141⟩,
  ⟨3869499, 0x100c2964a101381b40863e1023838c44a203⟩,
  ⟨3869591, 0x1049420070e4809c4123a31f080242061a3⟩,
  ⟨3869595, 0xc9420a1104872404e3a31f08314346225⟩,
  ⟨3869597, 0x128439202704088240ca3a31f0802418a201⟩,
  ⟨3870011, 0x48064a1050882401612b140889420e143⟩,
  ⟨3870109, 0x184942209060872405a3a31f083143821a3⟩,
  ⟨3870137, 0xc94214b050872404e3a31f0880c2060c7⟩,
  ⟨3870263, 0x42960e11238a1c00a3a30058f8c442105⟩,
  ⟨3870267, 0x28400614b013891c50e00b1d18f8c442105⟩,
  ⟨3870365, 0x18488640112380b41821c90838904206089⟩,
  ⟨3872311, 0x8c2964010338a1c00a2470808f8c20a265⟩,
  ⟨3872315, 0x4296043060891c50e3e31d18414192221⟩,
  ⟨3872359, 0x10405614b143891c24204b1f181143d2265⟩,
  ⟨3872371, 0xac296067021838450e2471f1812c3d2265⟩,
  ⟨3872374, 0xac94214b033900450e043095820c4ca145⟩,
  ⟨3872483, 0x48861c912380147c21210228e8c34e241⟩,
  ⟨3873335, 0x8c80614b25080142020651f08994582225⟩,
  ⟨3873339, 0x100c1420030a5809c48e00b16284144ca147⟩,
  ⟨3873435, 0x110c142065013872448e1250058e8c44e243⟩,
  ⟨3873847, 0x8c94214b021819c50e04b0958b043d2265⟩,
  ⟨3873851, 0x28494214b033809c50e04b0058b04256265⟩,
  ⟨3873977, 0x128414214b016819c8021c909286a42d2145⟩,
  ⟨3877179, 0x48060a10a5803408e3e3005889420e203⟩,
  ⟨3877277, 0x82439202706081b401a0ab0848f8c4ce0c5⟩,
  ⟨3877305, 0x12840da20901687241820a3084899c40a1a1⟩,
  ⟨3881015, 0x104296403080809c106305162899c582147⟩,
  ⟨3881019, 0x4296043201830401a3e31338b0444a107⟩,
  ⟨3881145, 0xc14214b01380343923e30818d0c4ce301⟩,
  ⟨3884347, 0xc04a0cb050852c09a2e51d1852418e323⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part005Safe : Family 0 11 even13Part005 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part006 : List Profile := [
  ⟨3884395, 0xc2960cb01482ac09a0e91d18b94706141⟩,
  ⟨3884843, 0xc04a14b06582ac09a3a30748e0c48a143⟩,
  ⟨3884899, 0x1b42960ab014900408a2470268e0c08e141⟩,
  ⟨3884906, 0x14040da4a105580a48020e9095831434a1e1⟩,
  ⟨3887719, 0x10429602b090813448e0451b2812c4ca3e1⟩,
  ⟨3891515, 0xc04a0a1026882401a1091728524682205⟩,
  ⟨3891547, 0x110c04a0a1001813401a1090c388146422e3⟩,
  ⟨3891563, 0xc04a04d06582ac4120e31538e0c5c6187⟩,
  ⟨3891571, 0x1340da043070852c01a0290848e0c5ca321⟩,
  ⟨3895351, 0x40860e10a5813401a2e50848524682323⟩,
  ⟨3895355, 0x408614b060813401a3651708d0c4ce147⟩,
  ⟨3895387, 0x4886043060813401a2a71138c045c6187⟩,
  ⟨3895399, 0x1040461210a5813401a3431728c04292147⟩,
  ⟨3895403, 0x4296121026811401a0a71b290045c6323⟩,
  ⟨3895405, 0x8c0c24030a5848401a08b180851c5c6187⟩,
  ⟨3895406, 0x52c242403015819c1060a7182822c6423e1⟩,
  ⟨3895411, 0x384296043033813401a0291b290045c6323⟩,
  ⟨3895414, 0x52c05606720184841060a7182822c6423e1⟩,
  ⟨4569271, 0x429600d08583840862e70848f04602107⟩,
  ⟨4670391, 0x10474a02302688247061c70048914206143⟩,
  ⟨4678071, 0x441204d006810c08e1491f08d04212007⟩,
  ⟨4678551, 0x409a209006810c8020071c1811c682201⟩,
  ⟨4679863, 0x429600d07081340861490848f846422e3⟩,
  ⟨4679917, 0x8c0061c90a5832c00a1491a185047c2321⟩,
  ⟨4906075, 0x470a043060813419604b1738b0c546265⟩,
  ⟨4936551, 0x1040463050268824802149023890c282147⟩,
  ⟨4954679, 0x42160e1046891c58a0ad025802c542107⟩,
  ⟨4954683, 0x429610b060891c5ce0ad025802c44a107⟩,
  ⟨5096167, 0x10404608d026891c2920090a0871c702245⟩,
  ⟨5123309, 0x18458e287015910401a00b042839454a145⟩,
  ⟨5138669, 0xac0062c71a2832c00a4210038524282321⟩,
  ⟨5148270, 0x118c90202b16382b40d20831b1848c10e221⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part006Safe : Family 0 11 even13Part006 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part007 : List Profile := [
  ⟨5148278, 0xf0c0560ad163842c8c2069041848c30a087⟩,
  ⟨5151854, 0x20490202b0468a1c2420691428224192265⟩,
  ⟨5151862, 0x42c1c202b0218f0c0d22c723082243ca185⟩,
  ⟨5161703, 0x23404604d1d282b4882069042821c6c61a5⟩,
  ⟨5163623, 0x409a2c70c482b42420832108b9c30a263⟩,
  ⟨5163630, 0x20409a02904681a48c23c3094821c34a381⟩,
  ⟨5167159, 0x41c2043046813478604b1738a8c586265⟩,
  ⟨5167163, 0x40860c11c2813419604b1738a8c586265⟩,
  ⟨5167214, 0x118c10202b24081a458e0c30a0898c6c6227⟩,
  ⟨5167222, 0x10c09a0e103492040562c70258d8c4c6227⟩,
  ⟨5355703, 0x429600d08583840862e71e0842420e301⟩,
  ⟨5362359, 0x10411a04d12380b45ce1011e0871c1061c5⟩,
  ⟨5363895, 0x82341c204302585246061071508b0e04f029⟩,
  ⟨5364279, 0x411a04d12385241d604b056802c0122a1⟩,
  ⟨5364283, 0x42960cb026812c15a2e7075802c012263⟩,
  ⟨5364375, 0x411a04d123812c15a2e7003802c0121c5⟩,
  ⟨5464539, 0x110c00604d012828401a1870848c845c6205⟩,
  ⟨5464987, 0x110c00604d01680344ce0a91a183a4206205⟩,
  ⟨5465451, 0xc29604d06590040560a71c1838c092321⟩,
  ⟨5478967, 0x421608d021891c5ce04b00483ac3c63c1⟩,
  ⟨5478971, 0x488610b021891c0960eb0048a84192147⟩,
  ⟨5481373, 0x18405a10b1048e948020c1103868440a103⟩,
  ⟨5552311, 0xf0c11a10b070810c05a2e7035812c54a107⟩,
  ⟨5560503, 0x10478608d0268b9c05a04b080801c5861c5⟩,
  ⟨5564599, 0x234786023173813408606b0e38214112341⟩,
  ⟨5564647, 0x10404608d0268b9c24200d0e38d8c702263⟩,
  ⟨5647591, 0x110c0822871d290840560850418a9428a163⟩,
  ⟨5647597, 0x1840462c714380347c6121114861c502145⟩,
  ⟨5647815, 0x450e209006829c08e3e3005801c4521e7⟩,
  ⟨5672647, 0x110415a28701582340d61890758214016181⟩,
  ⟨5678791, 0x450e08d056803400e2e7091812450a187⟩,
  ⟨5678798, 0x110c0562870c482b40d6421022812410a181⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part007Safe : Family 0 11 even13Part007 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part008 : List Profile := [
  ⟨5685943, 0x10411a04d1e1808c38e1010a484146c2323⟩,
  ⟨5685991, 0x23409a3a521082b405a069173821410e083⟩,
  ⟨5693623, 0x10404608d02680342022e7192899c6822a5⟩,
  ⟨5693659, 0x110c056003026810c01a007084861c702321⟩,
  ⟨5693671, 0x10411a04d09080ac01a3250038d8c292381⟩,
  ⟨5693677, 0x8c11a34500284840d200d1738c94682187⟩,
  ⟨5694103, 0x13411a0651d280b400e08521082b45ce087⟩,
  ⟨5694107, 0x110c09a00302180b4196267075871c20a323⟩,
  ⟨5694109, 0x42c11a02d0328e941160c1056871c48a087⟩,
  ⟨5694151, 0x411a04d00682b41d62e7043802438e187⟩,
  ⟨5694158, 0x20411a02b026858431206b21082147c6361⟩,
  ⟨5694163, 0x110c09a04301581943120eb084802430e323⟩,
  ⟨5694166, 0x23409a02d1d281ac8820e705682142c2245⟩,
  ⟨5694170, 0x110c0560a308581ac19642107384a4302381⟩,
  ⟨5694172, 0x23405a10b0518f0c18206b2208694306381⟩,
  ⟨5823579, 0x4942385021830409a04b1c086144c22c1⟩,
  ⟨5827675, 0x470a4a1021830409a1a91428984682223⟩,
  ⟨5838567, 0x250810404614b0e480240960490a2888604301f⟩,
  ⟨5840109, 0x128429602d0408724746067005821428a089⟩,
  ⟨5853927, 0x10470a4a101181340120870a3871c38a1a5⟩,
  ⟨5855415, 0x494214b026838408604b17288945861c5⟩,
  ⟨5855469, 0x8c00614b0e480147462c5065802c112263⟩,
  ⟨5870263, 0x494208d0858384086303192878c20a3a1⟩,
  ⟨5872183, 0x421608d021891c5ce0eb004812c7821e3⟩,
  ⟨5872187, 0x414214b085891c5ce00b025802420e147⟩,
  ⟨5882599, 0x128411a02902684840d20a91e08c94106361⟩,
  ⟨5886135, 0x128408214b02684041060291928b946c2147⟩,
  ⟨5886171, 0xe1494202d05481340d23250b0811424a381⟩,
  ⟨5886183, 0x494208d02684841523250418f045461c5⟩,
  ⟨5886189, 0x18494208d0e480a424232504183247022a3⟩,
  ⟨5886631, 0x104942023046813410e0091e0871c34a1c5⟩,
  ⟨5888055, 0x49420e1021823409a04b1508d844c63c1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part008Safe : Family 0 11 even13Part008 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part009 : List Profile := [
  ⟨5888059, 0x4942385021830409a04b1508d844c6147⟩,
  ⟨5888109, 0x8c8060030a580145ce0cb005898c6c2089⟩,
  ⟨5888551, 0x1040464a1026823401200b0258a844c6381⟩,
  ⟨5888555, 0x429604d075832c15a04b0048b9c016263⟩,
  ⟨5888557, 0x1840464030a5832c292009064821c34a381⟩,
  ⟨5888558, 0x26080a411a0eb0b58b1415a04b0f18b06007009⟩,
  ⟨5909741, 0x110c0c20231438e944521210c38a0428a089⟩,
  ⟨5909819, 0xc412287050809c7c63a5084802c502143⟩,
  ⟨5909867, 0x110c0062870158e9400a229074881430e141⟩,
  ⟨5909965, 0x130488606301582ac1d22290b4899c40a1a1⟩,
  ⟨5912939, 0x118c9420ab01588240ce0c9090838c40a265⟩,
  ⟨5913415, 0x4886463182802c15a0090748a843c21a3⟩,
  ⟨5924155, 0xc942025050813441210913388145060c7⟩,
  ⟨5924203, 0xc94202510481344520ab071881430e283⟩,
  ⟨5927275, 0xe1400604d0158c140960a70228314706301⟩,
  ⟨5927991, 0x8e141c2043026812c2921471808a0e04f015⟩,
  ⟨5927995, 0x1c280a40860c1026819c0963831708d0604f015⟩,
  ⟨5928027, 0x50800c94202b026812c30e0491138c06057015⟩,
  ⟨5928043, 0x8e1409a12105381140963831708d0604f015⟩,
  ⟨5928051, 0x1c2838405604d021819c096383180899604f015⟩,
  ⟨5937719, 0x494208d085801401632500483ac542089⟩,
  ⟨5937723, 0x110c142003085809c60a325005851c486105⟩,
  ⟨5938267, 0x110c142003085809c31204b1138c0c0922c1⟩,
  ⟨5948135, 0x23494204d05680a42420691928914106361⟩,
  ⟨5952603, 0xe14086003015928409a0450258a8c646265⟩,
  ⟨5964727, 0x128408214b01687247c23a30428704106087⟩,
  ⟨5965543, 0x494214b0e48f8410a0050228e8c34e087⟩,
  ⟨5965671, 0x10404614b2008a1c7c604712381242861e1⟩,
  ⟨5965678, 0x110c982063015900415a0eb110869c306167⟩,
  ⟨5966651, 0x480614b25082b40160090748414402107⟩,
  ⟨5966743, 0x104392007104809c74a4011628214206089⟩,
  ⟨5966747, 0xc9422090e48094802007056868c20e225⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part009Safe : Family 0 11 even13Part009 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part010 : List Profile := [
  ⟨5966749, 0x18439202d1048e948020071f182142061a1⟩,
  ⟨5967085, 0x18404614b1d290043923e3042851430a141⟩,
  ⟨5967309, 0x110c0c64630158e9400e0ab0b5880c3821a9⟩,
  ⟨5969511, 0x10494202b0a58a1c2423e102583ac442145⟩,
  ⟨5970487, 0x110c082023201891c01200b132878c20a147⟩,
  ⟨5970491, 0x100c1420030a5809c48e2c500584144ca147⟩,
  ⟨5971053, 0x18494214b0158a1c802121041899428a147⟩,
  ⟨5980635, 0x8e141560cb1d18e0c1d20470628606053013⟩,
  ⟨5980903, 0x104296029026891c0120451d18e0c282245⟩,
  ⟨5981547, 0xc2960cb01482ac09a0e91d18e0c5ca141⟩,
  ⟨5981643, 0x18e1415602b0658e0c1d23a30628606053013⟩,
  ⟨5981863, 0x10404614b026802448e4011c1812434a221⟩,
  ⟨5981923, 0x470a247004811415204d1c18e8c282241⟩,
  ⟨5981995, 0xc04a14b026832c1563a31c183a448a143⟩,
  ⟨5982051, 0x42960ab1d2900409a0450238524282323⟩,
  ⟨5982058, 0x18c8c64a10a580a415a04517285a434e145⟩,
  ⟨5984871, 0x10404614b250813401240104386944ca147⟩,
  ⟨5997239, 0x52c05a06508580141c24011238b9c2063a1⟩,
  ⟨5997287, 0x23405a1c9034900400a3a50428f8c106087⟩,
  ⟨5997469, 0xc05a10b1048e948020071f182a4342103⟩,
  ⟨5997493, 0x110c05a0651d290043920ad00382143c2167⟩,
  ⟨5998029, 0x130410202d03488248020851f185a43421c3⟩,
  ⟨5998279, 0x10411a02d0e490043120851f183ac2c21e5⟩,
  ⟨5998286, 0x110c98202b034900415a045042869c2d21e5⟩,
  ⟨5999159, 0x8c29610b002819448e2e708088947463c1⟩,
  ⟨5999163, 0x52c04e10b032810c18224717388947463c1⟩,
  ⟨5999389, 0x18404e08d0858e948021270628b141d2089⟩,
  ⟨5999417, 0x52c8c602703282ac74a10117383a47c2201⟩,
  ⟨5999473, 0x110c8c606901582ac74a0e90918f84282201⟩,
  ⟨5999949, 0x110c8c602b0348e941860e505585ac352203⟩,
  ⟨6001207, 0x411a10b021891c8020090758f8c20a1e3⟩,
  ⟨6001211, 0x42964a1021842c01210506483ac64a147⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part010Safe : Family 0 11 even13Part010 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part011 : List Profile := [
  ⟨6002743, 0x41c24a1021842c11a3251508c0c20e089⟩,
  ⟨6002747, 0x42964a1021842c18204b1608c0c20e147⟩,
  ⟨6002797, 0x130488602b00284840d2083192899444a3e1⟩,
  ⟨6003223, 0x411a10b00483ac48e0ad173802c0961e3⟩,
  ⟨6003227, 0x4886043085891c0120eb0258a84192227⟩,
  ⟨6003229, 0xc11a027250842c8020ad075821c20a243⟩,
  ⟨6003239, 0x48064a1002852c1060090058994582147⟩,
  ⟨6003243, 0x852c00a0eb1238b9c096009005851e053013⟩,
  ⟨6003245, 0x8c98244303380140124010b38a844ca1a9⟩,
  ⟨6003246, 0x11930411a16b16282b40961e31328b06007009⟩,
  ⟨6003251, 0x110c04e10b033840448e0ad075812c6062a1⟩,
  ⟨6003253, 0x130488602703382b4106401004859c542265⟩,
  ⟨6003254, 0x1304886027070810c0ce04b1518b044ca3e1⟩,
  ⟨6003257, 0x130404e0670a5838415a16b1928b1420a265⟩,
  ⟨6003258, 0x130404e067070852c15a16b1628c9420a265⟩,
  ⟨6003789, 0x20405608d25081a41862870b58c944ca1a9⟩,
  ⟨6040813, 0x118c05a2c704081ac24200d045899c54a223⟩,
  ⟨6048219, 0xb1c00646101681340860cb172801c5861a3⟩,
  ⟨6052023, 0xe1490202d026810c1c206b0258a8428e1c5⟩,
  ⟨6052314, 0x130458e46103582ac04e2e5092839418a1a9⟩,
  ⟨6052747, 0xe148c20ad01681ac09a0cb075811c18a1a3⟩,
  ⟨6056173, 0x130458e02d03580142421c717283942921a9⟩,
  ⟨6071221, 0x1ac05a08d1a280141d6461006849c2ca267⟩,
  ⟨6073435, 0x2840062c7240809c21600b14286a430a281⟩,
  ⟨6076471, 0x10458e0e1085809c01a2e7005842454a301⟩,
  ⟨6076475, 0x2840062c7085809c01a4610058a84602147⟩,
  ⟨6076526, 0x130404612105382348c20690f38b846c61a9⟩,
  ⟨6076534, 0x130458e027034829c2424610418d8c5c2227⟩,
  ⟨6079207, 0x10411a04d1e180b45ce381042821c38e083⟩,
  ⟨6081127, 0x10404608d2308134312121122898c112361⟩,
  ⟨6081134, 0xa40d22c7230813415a0cb094820c10e2e5⟩,
  ⟨6082743, 0x10409a08d1e184045ce0830148c947022a3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part011Safe : Family 0 11 even13Part011 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part012 : List Profile := [
  ⟨6084663, 0x41c2043046918409a3c31508d84112263⟩,
  ⟨6084667, 0x4086385060918409a0cb15086a46c2263⟩,
  ⟨6084718, 0x130410202923081a411a0c30a08b946c22c3⟩,
  ⟨6084726, 0x10c9420e10348b1c09a0290258d8c582227⟩,
  ⟨6086893, 0x118c11a06b01480142422e70418624702363⟩,
  ⟨6087397, 0x130411a06b01480142424610738e0434a363⟩,
  ⟨6088759, 0x41c2043163803409a1091728a94292321⟩,
  ⟨6088763, 0x470a043060803409a2e70848a94682263⟩,
  ⟨6088795, 0x40862c70608b9c09a00d0848a94642187⟩,
  ⟨6088807, 0x10404612116381343122291728524642089⟩,
  ⟨6088811, 0x458e04d0908b9c14e0450068c9454a363⟩,
  ⟨6088813, 0x13040d208d01480142422e70418c946c6381⟩,
  ⟨6088814, 0x2040d22c725080a468a0c30a088a45ca321⟩,
  ⟨6088819, 0x41c22c70268b9c7860a7084850454a321⟩,
  ⟨6088822, 0x13040d202704684845ce0a70418c946c6381⟩,
  ⟨6404279, 0x429600d08583840863c11738424602107⟩,
  ⟨6412855, 0x41c208d026891c54e0ad0a4802c6c2105⟩,
  ⟨6478391, 0x411a0430268c1454e0090a4820c48a2c3⟩,
  ⟨6478939, 0x14841420cb013812c5ce0690958124606263⟩,
  ⟨6509415, 0x52c80202b02682b46ca121033891c106265⟩,
  ⟨6511159, 0x8c29604d033840448e0ad162812c48a265⟩,
  ⟨6511163, 0x4296043060813409624716289144ca147⟩,
  ⟨6514027, 0x429604d065829c6ca0e91f08d0c08e141⟩,
  ⟨6517095, 0x10404604d104803408e1651148f84292341⟩,
  ⟨6517099, 0x13429602b0068d9414e40109081140da323⟩,
  ⟨6517101, 0x14840560cb00284840da36515383a47c2143⟩,
  ⟨6517102, 0x1340560cb10484846ca0a7036838c54e3e1⟩,
  ⟨6527543, 0x42160e1046891c0960ad162802c542107⟩,
  ⟨6533485, 0x148404a0a71148d9431206d071830c7c22e1⟩,
  ⟨6534254, 0x14840460690538e942824011b2830c28e2e1⟩,
  ⟨6633655, 0x48462c70e4810c00e04b042822c602147⟩,
  ⟨6646551, 0x810c58e00d153822c0122451008b0e053007⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part012Safe : Family 0 11 even13Part012 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part013 : List Profile := [
  ⟨6661045, 0x8c0da4230a58d1415208b09488a42ce143⟩,
  ⟨6662327, 0x8c0d614b0858034152101084822c6c63a1⟩,
  ⟨6670903, 0x411a0e1153813448e0ad0a4802c20a361⟩,
  ⟨6696167, 0x10488228716380ac01a12b00581144c2145⟩,
  ⟨6696173, 0x8c58e06b143908414e00d04584ac2c6281⟩,
  ⟨6696391, 0xa1c58e02b21081ac14e08b00684ac08a165⟩,
  ⟨6707767, 0x458e4230218134012149153820c28e2c1⟩,
  ⟨6707771, 0x2840062c7014832c09a383025802c4862c1⟩,
  ⟨6707830, 0x1484846441021819c04e1290418a844ca323⟩,
  ⟨6721142, 0x110458e42308582b40d20e1013821c20a185⟩,
  ⟨6721223, 0x110415a02b143823474a06b0038214016181⟩,
  ⟨6736439, 0x411a0e10268f0c54e0ad0a4821c20a361⟩,
  ⟨6736487, 0x411a04d1d282b42422a7173820c6c6263⟩,
  ⟨6736499, 0x458e043070862409a4210a48614586105⟩,
  ⟨6736502, 0x11040860690858b1c84602707284a434a323⟩,
  ⟨6736598, 0x148488202b03582b410a3a507385ac30a181⟩,
  ⟨6751159, 0x8c2964410e48e947c20050328024402087⟩,
  ⟨6751975, 0x42963a50e4900415a3650418884246087⟩,
  ⟨6752103, 0x110429602b14381b448e0051f08484106201⟩,
  ⟨6752110, 0x110405642314381b415a2090228484306143⟩,
  ⟨6753083, 0x14840024410508e947c20c508280243c2203⟩,
  ⟨6753175, 0x1048821c90038b1c04e2470048f842061a3⟩,
  ⟨6753179, 0x11043922c721182b404e0c1032831444a203⟩,
  ⟨6753181, 0x1484882027036801c1462470948f8420a201⟩,
  ⟨6756135, 0x488214b143811c00a24704181247c2201⟩,
  ⟨6756139, 0x48822090568a1c60a0470718314192201⟩,
  ⟨6756141, 0x12910429606d2118a1c2560e3110851600b017⟩,
  ⟨6756142, 0x9488214b143811c84606d056838c442145⟩,
  ⟨6756919, 0x14841c2043013819448e401162851c542265⟩,
  ⟨6756923, 0x1484002043060891c58a4010a384144ca1e3⟩,
  ⟨6757163, 0x148404a0030568c140962c50748a844020c9⟩,
  ⟨6757675, 0x4882287211801458e047071851c18a203⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part013Safe : Family 0 11 even13Part013 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part014 : List Profile := [
  ⟨6758839, 0x8c8462090e48d9408606d042842440a1a1⟩,
  ⟨6759783, 0xa1c296423015829c0da08b11484ac1d2141⟩,
  ⟨6760631, 0x8c2961c9035803410a0430458f8444a343⟩,
  ⟨6760855, 0x104392209006809c00e2c50428f84206343⟩,
  ⟨6760883, 0x148404e42322082a40da10107488943462a5⟩,
  ⟨6763630, 0x52c05628721191040ce0a704184ac092145⟩,
  ⟨6763815, 0x450e423104910400a165095820c446265⟩,
  ⟨6764599, 0x1041c214b1a2803404e2c50058424582265⟩,
  ⟨6764603, 0x28400614b1a2803404e4410058b0444a265⟩,
  ⟨6767415, 0x409a3a510482b454e3650808914106201⟩,
  ⟨6767419, 0x409a3a502188246ca2a70718f8408e201⟩,
  ⟨6767463, 0x1042963a502680a4802365022811c282323⟩,
  ⟨6767470, 0x1b409a42322080ac15a209094838c18a201⟩,
  ⟨6767475, 0xe9409a02910482b40ca3650228a9c202245⟩,
  ⟨6767542, 0x52c0da42301491043920ad094838c3c2167⟩,
  ⟨6769207, 0x429604d1d2910415a101041889448a263⟩,
  ⟨6769211, 0x458e04d065830454e0ad1628414016263⟩,
  ⟨6775095, 0x4086423026852c08e1490418424682323⟩,
  ⟨6775143, 0x10404604d211852c08e2290a08524682323⟩,
  ⟨6775155, 0x140da209014803468a0451b2811c842165⟩,
  ⟨6775222, 0x108c05206d054852c68a101045838c452321⟩,
  ⟨6776887, 0x41c214b021803409a1490848b8c7c2321⟩,
  ⟨6776891, 0x4296043006830409a1490848b8c7c2321⟩,
  ⟨6777014, 0x148404e0a90358e9410a0e708190846ca089⟩,
  ⟨6872155, 0x470a04306583045ce04b0268b0c6c2261⟩,
  ⟨6876251, 0x470a00d02181341822e71538e0430a263⟩,
  ⟨6876445, 0x9418200d046842c0da0ab0458a9c5ca2c3⟩,
  ⟨6887143, 0x8c0821c90a5891c6ca04b09587a438a163⟩,
  ⟨6902631, 0x104046385123852409a3a3023850428e243⟩,
  ⟨6904718, 0x94102385036918c1963650928b0c34a1e3⟩,
  ⟨6918839, 0x8c48e14b173842c0ce0430f4812c0123a1⟩,
  ⟨6920759, 0x42160e1046891c0862e71d18c0c3c6089⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part014Safe : Family 0 11 even13Part014 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part015 : List Profile := [
  ⟨6934893, 0x231809419614b055838c2920c31728e86007019⟩,
  ⟨6936631, 0x838408608d02585245822a30838f0604f029⟩,
  ⟨6936635, 0x40860c11c2832c09604d0a48a84586361⟩,
  ⟨6937127, 0x10404604d046891c2920090058a9c34a381⟩,
  ⟨6958317, 0x29080ac74a08b053801c2562290b5869e007019⟩,
  ⟨6958395, 0x8a1c14200d08484ac0162831308516057025⟩,
  ⟨6958443, 0x1882450e02b1d2801408a2050c3850604b023⟩,
  ⟨6958541, 0x148405606d04582ac01a12b114801c2d6203⟩,
  ⟨6961515, 0x23182ac056209033830c1c600b102899604b027⟩,
  ⟨6968167, 0x104046209182813454e0090a48914282147⟩,
  ⟨6969959, 0x8c70a305026819c0121490568a9c10e1a5⟩,
  ⟨6970423, 0x470a0e10218c1409a2a70a4869c28e2c1⟩,
  ⟨6970427, 0x41423850658a9c29204d06384ac0922c1⟩,
  ⟨6970459, 0x470a043060832c70604d153831c582265⟩,
  ⟨6970475, 0x470a287182801454e14902284ac2822c1⟩,
  ⟨6970483, 0x14841c20670218e9404e2a71c1869c5ca263⟩,
  ⟨6972727, 0x470a04d0218e94292109023820c40a321⟩,
  ⟨6972731, 0xe1405204d06581b4706043153811c1d20c7⟩,
  ⟨6972779, 0x470a0cb0268a9c15614907484ac282283⟩,
  ⟨6974519, 0x10470a02300681342121490958a04092321⟩,
  ⟨6974523, 0x470a0c1065810c70604d153831c506263⟩,
  ⟨6974555, 0x470a04300681347060c1153898c506185⟩,
  ⟨6974571, 0xe1400602b00681347062a70538114092321⟩,
  ⟨6974579, 0x470a46300682942560e50a48a04642169⟩,
  ⟨6975847, 0x409a1211048c141562291728524106205⟩,
  ⟨6975851, 0xac09a0ab1048c14706067090838c54e187⟩,
  ⟨6975853, 0x118c70a02b03682ac1960c307185242ca323⟩,
  ⟨6975854, 0x118c70a02b055832c0da0c30a4838c2ca323⟩,
  ⟨6976567, 0x470a0430268a9c29208318284ac446301⟩,
  ⟨6976571, 0xe14052043060803409a0671538e0c5c2341⟩,
  ⟨6976603, 0xe14006043015813470600d1538114602265⟩,
  ⟨6976619, 0xe1400602b15380347060a70268114092301⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part015Safe : Family 0 11 even13Part015 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part016 : List Profile := [
  ⟨6976627, 0x14841c2029006819c14a2a71c18b942d2321⟩,
  ⟨7013303, 0x8c2963650e4891c7c20651d1810c10a1c1⟩,
  ⟨7014119, 0x42963a52008d943920ad0228214282145⟩,
  ⟨7014247, 0x100c29602b0368d9448e3e10028484106201⟩,
  ⟨7014254, 0x14840564010368d9415a2470228484306143⟩,
  ⟨7015227, 0x100c296027036891c58a0431f0811c1c6201⟩,
  ⟨7015319, 0x1c74a1c901388248020650568b1410a103⟩,
  ⟨7015323, 0xc4123a50e4809c8020ad0038b14346103⟩,
  ⟨7015325, 0x148404e06d200801c48e365056821420a103⟩,
  ⟨7017319, 0x100c05614b1b2848448e0670028f84106265⟩,
  ⟨7018087, 0x100c05614b033891c6ca08309080147c2265⟩,
  ⟨7018279, 0x480614b0238d9448e0050418f84092201⟩,
  ⟨7018283, 0x948c614b02382b41c62470368d943d2221⟩,
  ⟨7018285, 0x29080940da4011238d942560e3120878600b017⟩,
  ⟨7018286, 0x118c04a0470a58d9448e06d056838c3d2221⟩,
  ⟨7019063, 0x10480614b070809c48e2c5005899420a147⟩,
  ⟨7019067, 0x100c1420030a5809c48e2c500584144ca147⟩,
  ⟨7019307, 0x948c614b05681b41c60471238d943d2201⟩,
  ⟨7019819, 0x148404a0670528e9408e0e91b2812c7c2261⟩,
  ⟨7029607, 0x42963a50558134802149022811c282323⟩,
  ⟨7029614, 0x118c70a06d055832c052383023838c306167⟩,
  ⟨7030123, 0x32c00614b01482ac09a3830748b94746141⟩,
  ⟨7030567, 0x10404614b026891c802365095812434a201⟩,
  ⟨7030571, 0x52c0da0cb01482941c62872008e0c08e167⟩,
  ⟨7030573, 0x948c606d0a582942562471b28b941c6221⟩,
  ⟨7030574, 0x52c19606d14380a408e0a52008e0c1c6167⟩,
  ⟨7030627, 0x1b405614b056811448e1212008d9409a143⟩,
  ⟨7030634, 0x1b405614b056832c50e4010718524246167⟩,
  ⟨7032359, 0x1040463851d281342562a70a4889434a087⟩,
  ⟨7032363, 0x1832c2960291438e8c70616b0d2851600f005⟩,
  ⟨7032365, 0xc1020cb0a580a450e1692008e0c34a145⟩,
  ⟨7032366, 0x8c0c214b0268e942564010a4869444a167⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part016Safe : Family 0 11 even13Part016 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part017 : List Profile := [
  ⟨7032462, 0x8470a04d065839c10a0a91c18e8c34e167⟩,
  ⟨7033191, 0x42420ab026882460a1491538b94106147⟩,
  ⟨7033195, 0x2ac8c602b104832c0da0e30a483141863e1⟩,
  ⟨7033197, 0x118c0560ab104832c0da149061838c18a3e1⟩,
  ⟨7033198, 0x118c0560ab104832c0da14906183141c63e1⟩,
  ⟨7033447, 0x10470a02b090891c09a1490418e8c486147⟩,
  ⟨7033639, 0x10404614b0268c14012149043812c48a147⟩,
  ⟨7033643, 0x148404a0ab036811c1960e90a4812c7c21e3⟩,
  ⟨7033645, 0x118c10238501481b40120cb1c186942ce1e3⟩,
  ⟨7033646, 0x14840460ab02381b4196149025859c3c63e1⟩,
  ⟨7033671, 0x8e1415a365022812c08e087132860e053027⟩,
  ⟨7033699, 0x148405606d055891c08a1490a0848c54e3e1⟩,
  ⟨7033701, 0x118c05606d05584842962470718e0c3d2201⟩,
  ⟨7033702, 0x148415602b036891c292123022850454e3e1⟩,
  ⟨7034935, 0x41c214b0218c1409a14902588945ca2c3⟩,
  ⟨7034939, 0x4296043060832c09a2c50258b944ca2c3⟩,
  ⟨7035431, 0x10404614b0268c14012149025802c28e2c1⟩,
  ⟨7035435, 0x23180a40ce14b0028e946ca1a50b38f8600f009⟩,
  ⟨7035437, 0x8c8c60670a5801474a0090a486942ce3e1⟩,
  ⟨7035438, 0x14852c09a0830658d9415a3a30b38b96007009⟩,
  ⟨7089389, 0x1484046423035829c45208b0958a042d20c7⟩,
  ⟨7100878, 0x120404a4631c282ac0da0e7023889c4c61a1⟩,
  ⟨7100890, 0x14849020ab036830404e04b0b5889c542263⟩,
  ⟨7101326, 0x148490202503682b42520e70258b943c2263⟩,
  ⟨7105351, 0x458e461006813415a045023859430e321⟩,
  ⟨7114358, 0x120458e10b05681a404e0e114285ac20a185⟩,
  ⟨7119797, 0x8c0da4632118234156087045849c54a143⟩,
  ⟨7122011, 0x28404e2c7006842c0d22e714284ac016185⟩,
  ⟨7122030, 0x8c90234516381a414e2850b5830c18e223⟩,
  ⟨7122038, 0x1484902069013829c10612b14285ac30a283⟩,
  ⟨7129703, 0x458e04d0568f0c2422a7173820c4c6185⟩,
  ⟨7136101, 0x8c8c606d04682b410e18909185246c61a5⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part017Safe : Family 0 11 even13Part017 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part018 : List Profile := [
  ⟨7137335, 0x41c2043046803409a2a70a48b94642381⟩,
  ⟨7137339, 0x408638506080345ce04d0848a944c6341⟩,
  ⟨7137371, 0x40860c116380345ce04d0848a94642187⟩,
  ⟨7137383, 0x1040461210268b1c01a2290a48b9454a321⟩,
  ⟨7137387, 0x118c0520050348b1c24200d1738394586363⟩,
  ⟨7137389, 0x118c1020290348e142422e70068b0c3ce185⟩,
  ⟨7137390, 0x118c10248101481a458e0c30a08b94586185⟩,
  ⟨7137395, 0x3840d2027021803458e4611a28b9430a263⟩,
  ⟨7137398, 0x1204086069070809c58e10b17288a4112321⟩,
  ⟨7144375, 0x108c04614b0e482b47463650328214382087⟩,
  ⟨7145191, 0x484614b0e482b46ca3a30228214282145⟩,
  ⟨7145319, 0x8c8464030a581b415a3650238504402145⟩,
  ⟨7145326, 0x148404642323081b415a0470638884306167⟩,
  ⟨7146299, 0x100c29642301282b40da0e3162811c3c2203⟩,
  ⟨7146391, 0x108c08200716391843920270048224402087⟩,
  ⟨7146395, 0x148484646101382b400e06d0948414402167⟩,
  ⟨7146397, 0x1484846027230801c0da0ad0948414402167⟩,
  ⟨7148215, 0x8c2961c912381946ca1e90218e8c10a147⟩,
  ⟨7148455, 0x8c84614b0e481b46ca005043812c10a147⟩,
  ⟨7148967, 0x8c84614b230872415612b033812428a143⟩,
  ⟨7148973, 0x948464630a582040da365095870c286145⟩,
  ⟨7149223, 0x8c84614b0e48d940ce04b00284ac10e1c5⟩,
  ⟨7149286, 0x148404648105681ac25204b0f485a4386241⟩,
  ⟨7149351, 0x480614b123811c15a0831b287a4092201⟩,
  ⟨7149355, 0x948c64230a581b41c60ad0238d94442145⟩,
  ⟨7149357, 0x240918c10214b03684ac2ce1e90638886003017⟩,
  ⟨7149358, 0x148404648102381b415a04b0f4859c486221⟩,
  ⟨7149751, 0x8c84614b0e481ac58a0050428e8c112103⟩,
  ⟨7150135, 0x211852c1c204301381947462c50a38b06053013⟩,
  ⟨7150139, 0x8b1c846043060812c58a147160878e053013⟩,
  ⟨7150231, 0x1048462c7013872400e0850258b1444e087⟩,
  ⟨7150235, 0x120458e02705681ac392007092812c2d6225⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part018Safe : Family 0 11 even13Part018 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part019 : List Profile := [
  ⟨7150237, 0x12048c60270508b1c0d616b092822444a2a1⟩,
  ⟨7150379, 0x148404a42305681b41c6461023880c3c6225⟩,
  ⟨7150471, 0x458e4610e4801c016247055889c10a1a1⟩,
  ⟨7150475, 0x148404a0ad21181b48c2007023868444a203⟩,
  ⟨7150477, 0x148404a08121191840da0890928b043c2243⟩,
  ⟨7150478, 0x148404a08123081b448e04704487a4486201⟩,
  ⟨7150759, 0x8c0824230a5872458a12b025858c28a1c5⟩,
  ⟨7150765, 0x8c9024630358b1c15212b063858c3d2261⟩,
  ⟨7150891, 0x148404a42323082ac1c606d023889c4c2145⟩,
  ⟨7150983, 0x48462c723082ac00e1c9095858c342203⟩,
  ⟨7150987, 0x148404a423055918400e12b036868c3822c1⟩,
  ⟨7150989, 0x148410202521191840da12b0d08894582261⟩,
  ⟨7150990, 0x148410202521184ac0da3650258704542203⟩,
  ⟨7151011, 0x49020ab16384ac00e1c902587a42c6203⟩,
  ⟨7151017, 0x148404a42323081b415612b003868c386145⟩,
  ⟨7160679, 0x8c70a06d056891c09a1211b28a9c4021a5⟩,
  ⟨7160686, 0x8c70a48123181b415a1290b38694402183⟩,
  ⟨7162766, 0x148404a423036839c8c20ad09486943c2263⟩,
  ⟨7176887, 0x429610b002838448e3a31b28f04206105⟩,
  ⟨7176935, 0x8c08208d0e48e8c3123650428f0410e181⟩,
  ⟨7177141, 0x8c296463036908c15a2e7094859c342201⟩,
  ⟨7177677, 0x9410208d0c481b43920851e08d9450a1a1⟩,
  ⟨7177927, 0x411a3c30e482b400e3650428604092285⟩,
  ⟨7177958, 0x8c8c64810a582a40d61291e088842d2181⟩,
  ⟨7178807, 0x8c29610b032891c00a2e70808e8c782225⟩,
  ⟨7192941, 0x29080941960ab061838c2922a71728e86007019⟩,
  ⟨7193191, 0x10404608d026891c2921410048a9c702245⟩,
  ⟨7193318, 0xa490238505681ac08a1c90948e8c2c2183⟩,
  ⟨7193445, 0x8c8c606d1c2920415a16709488043061a5⟩,
  ⟨7194679, 0x41c20430468f0c09a2a717382244c6361⟩,
  ⟨7194683, 0x810c1820cb0268a9c2922c31728d8605700d⟩,
  ⟨7194909, 0x9c8c60c104681b48460ab0628b9c3462c3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part019Safe : Family 0 11 even13Part019 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part020 : List Profile := [
  ⟨7195175, 0x10404608d240813454e0090d2802c4c6381⟩,
  ⟨7209911, 0x290800474a421055801c10a087082870604b01f⟩,
  ⟨7210727, 0x148484602b22082b40d60450048904092181⟩,
  ⟨7210807, 0x8c8462092208a1c15a06502389040921e1⟩,
  ⟨7210811, 0x108c04a20922082840da28709589043c2105⟩,
  ⟨7210855, 0x48462092208a1c15a0470418124306201⟩,
  ⟨7210862, 0x148484602b23081b415a045120848c10e1a7⟩,
  ⟨7211483, 0x290908c8c20ab036811c1d21a3062870600301f⟩,
  ⟨7211835, 0x1484846441056809c0da0c5074802420a201⟩,
  ⟨7211891, 0x148405642305691840da0e9094860c282201⟩,
  ⟨7211927, 0x118c902007104809c156047036802c112201⟩,
  ⟨7211931, 0x148484602523082b400e06d09484144061e1⟩,
  ⟨7211933, 0x148404a42323082b40da00709484143c2203⟩,
  ⟨7212263, 0x120450e2c701581ac84200509081144c2089⟩,
  ⟨7212269, 0x148405608121181ac8c212b130858c3ce1a7⟩,
  ⟨7212347, 0x2408a1c14202521081b42562810a18516057011⟩,
  ⟨7212395, 0x148405642323082ac0da0e5095831428a1a3⟩,
  ⟨7212445, 0x148484602523083040da0ab1408224382203⟩,
  ⟨7212473, 0x148484646101281b415612b003870c346145⟩,
  ⟨7212487, 0x1049022870158b1c84212b07489842c6181⟩,
  ⟨7212491, 0x148484646101282ac25606d0748a043461c1⟩,
  ⟨7212493, 0x148410202521191840da12b14087044061a7⟩,
  ⟨7212494, 0x1484102423012918425606d140880c3821a7⟩,
  ⟨7212599, 0x490228716383848420431408884112145⟩,
  ⟨7212603, 0x49024630508b1c01612b140888428a0c7⟩,
  ⟨7212647, 0x49022c714382b48420830908a04442145⟩,
  ⟨7212654, 0x1484056423031918415a083043898430a1e7⟩,
  ⟨7212659, 0x12048c602b03282b458e0e10b5898430a145⟩,
  ⟨7212662, 0x108c0564611438b1c0ca04307284ac4c2145⟩,
  ⟨7212701, 0x12048c60270358b1c15a0c10b58a044421a7⟩,
  ⟨7212743, 0x12040562c705681ac50e42102282142c2183⟩,
  ⟨7212750, 0x12048c602b16381ac15a16b07282143061a7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part020Safe : Family 0 11 even13Part020 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part021 : List Profile := [
  ⟨7212764, 0x12048c602b0358b1c15a16b07282143061a7⟩,
  ⟨7214647, 0x14840460412208c143d20870048414482147⟩,
  ⟨7214651, 0x14840020a1211910420a049120851c28a009⟩,
  ⟨7214710, 0x1484056423230819c15a083043848c486265⟩,
  ⟨7214887, 0x4902209143908408e0050418124482147⟩,
  ⟨7214891, 0x9441242323082b40da287023838c4821e1⟩,
  ⟨7214893, 0x1288248464610368a1c2560e3120878600b017⟩,
  ⟨7214894, 0x94412423230811c50e06d056838c4821e1⟩,
  ⟨7214902, 0x8c8462092308a1c0da0a50808414482227⟩,
  ⟨7214906, 0x9441242323081b450e0a5023838c44e241⟩,
  ⟨7215671, 0x1484046423220810c0ca009160851c4ca1e3⟩,
  ⟨7215675, 0x1484086065220908c04e0c1160851c486265⟩,
  ⟨7215734, 0x148484602b23082b40ce129041821c4ca1e3⟩,
  ⟨7215915, 0x148404a461055908c1c606d023889c3c6203⟩,
  ⟨7215930, 0x148404a42323082ac0da047071889c3c6203⟩,
  ⟨7215986, 0x14848460ad230809c0da121072890c406105⟩,
  ⟨7216183, 0x104902287163809c2020832108b044c2147⟩,
  ⟨7216187, 0x12041420031438b1c04e04b0a38b044c200b⟩,
  ⟨7216238, 0x120410202b1438b1c0ce12b0b58984096145⟩,
  ⟨7216246, 0xa1c84602b230810c0ce2c7095820c4c2145⟩,
  ⟨7216427, 0x1484902025055811c1d206d113812c3d2261⟩,
  ⟨7216442, 0x148484646101382ac0da047071889c18a203⟩,
  ⟨7218413, 0x148405608121181ac4522a50b4822c10a1a7⟩,
  ⟨7218487, 0x1040464231048a1c20208b0848814286283⟩,
  ⟨7218535, 0x4412287210848474a0a7045820c40a223⟩,
  ⟨7219437, 0xac58e06b1a2908c8c20a70038614186161⟩,
  ⟨7219571, 0x148404e06d055918408e00d0728a942d6203⟩,
  ⟨7220279, 0x450e423163810c8820830958984446145⟩,
  ⟨7220283, 0x4846345070810c58e461130869c446145⟩,
  ⟨7220315, 0x290809c08642323084ac1ca1a71308a0e007019⟩,
  ⟨7220327, 0x450e2c7211910414e1210418a9428a223⟩,
  ⟨7220331, 0x18c9024630158b1c14e0e50b58a9428a1a7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part021Safe : Family 0 11 even13Part021 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part022 : List Profile := [
  ⟨7220333, 0x18c9024630158b1c14e0e50b58a9428a1a7⟩,
  ⟨7220334, 0x18c9024630158b1c14e16b0728a9428a1a7⟩,
  ⟨7220339, 0x4a42423230829c1ca1210d38a9428a283⟩,
  ⟨7220342, 0x1049024630158b1c242187072869c54a145⟩,
  ⟨7220397, 0x8c9024630358b1c14a0850b5869c4462a5⟩,
  ⟨7220429, 0x148490202b035829c00e16b09588a43ce1a7⟩,
  ⟨7220453, 0x148404606b211829c25608b1148a042d21a7⟩,
  ⟨7220457, 0x148405606b230829c00e00d09585ac30a1e7⟩,
  ⟨7220460, 0x118c0d64230158b1c14e121072822c54a1a7⟩,
  ⟨7220503, 0x10484628701383a48822c7095888c346165⟩,
  ⟨7220531, 0x12048c602710482ac0da0e309585ac446261⟩,
  ⟨7220551, 0x10441228701580341164210958114092261⟩,
  ⟨7220579, 0x148405642323081b42560a7072859428a1a7⟩,
  ⟨7220677, 0x14840560ab03684ac01a00704585ac452203⟩,
  ⟨7222327, 0x1484046041080803484208b1528c044ca223⟩,
  ⟨7222331, 0x4a42481021838454a1e9170869c4ca229⟩,
  ⟨7222382, 0x1484056423230829c0ce0830618a942d2301⟩,
  ⟨7222390, 0x1484056423052819c8c21210418a94602265⟩,
  ⟨7222567, 0x8c08220914390842ca00d095822c446265⟩,
  ⟨7222582, 0x148404642305581b4116165095850c4522e1⟩,
  ⟨7223351, 0x14840020e10218034842301150822c4ca147⟩,
  ⟨7223355, 0x1484142003240809c2d604b1508c044ca227⟩,
  ⟨7223406, 0x12048c602b163829c0ce16b061820c6022a5⟩,
  ⟨7223414, 0x118c0562c7211829c242067041822c6022a5⟩,
  ⟨7223666, 0x148490202705581b408e16b025839454a203⟩,
  ⟨7226215, 0x470a3a502682ac54e0450a4850408e323⟩,
  ⟨7226222, 0x118c70a48103680a415a12906283a43c21a5⟩,
  ⟨7228007, 0x1040462c7026908c2422a71c1861434a263⟩,
  ⟨7228014, 0x14840c648101582b454e0830b586143ce263⟩,
  ⟨7228110, 0x148410202b1d291840d616b0428614112183⟩,
  ⟨7229806, 0x118c70a0ab24080ac0da0c506183a444e143⟩,
  ⟨7230247, 0x1040463852408134012087153869428e265⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part022Safe : Family 0 11 even13Part022 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part023 : List Profile := [
  ⟨7230251, 0x9441206d05581341c64230238a9c292227⟩,
  ⟨7230253, 0x118c10238524081b405212904386943c6227⟩,
  ⟨7230254, 0x9470a48102681b41560470718a9c646201⟩,
  ⟨7230310, 0x118c70a48103680a415a12904381143c61a5⟩,
  ⟨7231543, 0x20840458e423041809c54e149160851e05301b⟩,
  ⟨7231547, 0x50819c90238508081340962a1191899600301b⟩,
  ⟨7231598, 0x14840c608124080a42d604b15086143ce323⟩,
  ⟨7231606, 0x148408202b21184841062a71c186144c61e7⟩,
  ⟨7232039, 0x104046481163813401200b153869428e263⟩,
  ⟨7232043, 0x290819c9020ad094812c2d61e31608996003007⟩,
  ⟨7232045, 0x118c0520672408b1c10600509485ac542323⟩,
  ⟨7232046, 0x148410248101484a40ce16b0258a843ce323⟩,
  ⟨7232102, 0x14840520670568e948c2083091821c4862e5⟩,
  ⟨7233847, 0x408604d104838401a2e50848524682205⟩,
  ⟨7233895, 0x470a04d1d282ac08e2290b2820c292323⟩,
  ⟨7233907, 0x14840da00521180a408a0471c1850454e321⟩,
  ⟨7235639, 0x41c2043163803409a2e508485246422a5⟩,
  ⟨7235643, 0x40860e10068b1c09a2e50a488a454a321⟩,
  ⟨7235675, 0x18c0560431c2803409a3830728a9c682263⟩,
  ⟨7235687, 0x10458e02b090813401a045210852454a321⟩,
  ⟨7235691, 0x18c0562c7026829c1ca4230a08a9c706321⟩,
  ⟨7235693, 0x14840c602b04080342d62290a48a946421e7⟩,
  ⟨7235694, 0x18c05608116381348461411538e0c30a263⟩,
  ⟨7235699, 0x4a420e124080142822e515288a4682263⟩,
  ⟨7235702, 0x10470a02b026848474a0830a488a454a321⟩,
  ⟨7235804, 0x148405606b211829c2c246106183946822a5⟩,
  ⟨7235820, 0xac1023850358d141960c30b08a9c682149⟩,
  ⟨7237687, 0x104046385080813401a1491538d045c2147⟩,
  ⟨7237691, 0x10c70a029070920409a0670258b846822a5⟩,
  ⟨7237742, 0xe14056121026820c0ce3a5053918454a321⟩,
  ⟨7237750, 0xe1405604d090819c74a0a7041918454a321⟩,
  ⟨7237927, 0x8c09a423055811c41206d0b28524096147⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part023Safe : Family 0 11 even13Part023 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part024 : List Profile := [
  ⟨7237942, 0x120405246305581b441204707185943d2227⟩,
  ⟨7237990, 0x12048c60ab03688240520470a081143d22a5⟩,
  ⟨7238002, 0x12040da46301482ac41204702287a42822a5⟩,
  ⟨7387319, 0x13840020e1046810c1163251818a841121c5⟩,
  ⟨7387367, 0x13840460050468b9c2420691928c0c38a089⟩,
  ⟨7395895, 0x138400208d0a482b41d62a700487a410e105⟩,
  ⟨7396443, 0x1484086027060832c5ce0690258c0c702263⟩,
  ⟨7400539, 0x148404e0c10348b9c2d60a7065831c64a381⟩,
  ⟨7411431, 0x1040461c90a5891c6ca04b09587a438a163⟩,
  ⟨7420087, 0x10404614b00687241161011a1899c28e301⟩,
  ⟨7428663, 0x429604302683ac48e149004812c48a147⟩,
  ⟨7428667, 0x13840520670a582b41d61010258d943d22c1⟩,
  ⟨7431531, 0x290809401a0451b284ac54e2670a28b8e007005⟩,
  ⟨7432987, 0x148404e0c105681b401a36515389142ce201⟩,
  ⟨7433773, 0x148404600305285ac01a2290a48a046822c3⟩,
  ⟨7434966, 0x148405a0ad032891c1d608b092840c54e245⟩,
  ⟨7443127, 0x52c48e0670168b9c21604b05687a41d6101⟩,
  ⟨7444663, 0x138400208d192810c5ce007042841c606089⟩,
  ⟨7445047, 0x421608d021891c5ce0eb02580247821e3⟩,
  ⟨7445143, 0x411a24708583ac0960ad173802c0121e3⟩,
  ⟨7447477, 0x148405a06d056803411600713388a424e167⟩,
  ⟨7448759, 0x42960e1006842c0863250458f045c6225⟩,
  ⟨7450807, 0x52c01a04307080b40ce10b17387a464a3a1⟩,
  ⟨7450843, 0x148405a0a303480345ce0451928e843d2125⟩,
  ⟨7450855, 0x10424214b016872401a08b1928114742187⟩,
  ⟨7450861, 0x138405a08d0348484152325041822c7821c5⟩,
  ⟨7451287, 0x411a00d021801c2162e70f4802464a3a1⟩,
  ⟨7451317, 0x14840ce02d00682b45ce0071a187a424a167⟩,
  ⟨7452727, 0x1041c214b085803404e2e70058c94742225⟩,
  ⟨7452731, 0x284296027006842c0ce1011b28c947822e3⟩,
  ⟨7452823, 0x411a00d021801c39208b0428d0c782301⟩,
  ⟨7452839, 0x10404614b006872411600b0428d0c28e301⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part024Safe : Family 0 11 even13Part024 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part025 : List Profile := [
  ⟨7452851, 0x38401a14b03380b400a10b1738c942d63a1⟩,
  ⟨7452853, 0x38401a0670a580b42160a90458c942d63a1⟩,
  ⟨7452854, 0x1384296027033820c15216b0928c946ca3a1⟩,
  ⟨7457335, 0x23454e04d014819448e2e705680240160eb⟩,
  ⟨7459383, 0x8c11a24702684040ca0ad0a48a9c48a361⟩,
  ⟨7459510, 0x13840ce0e1016852c1521e902585242ce3a1⟩,
  ⟨7460919, 0x13840020e102182340961491608f0420e2a3⟩,
  ⟨7460923, 0x13841420670a5809c20204b0a48b046063a1⟩,
  ⟨7461046, 0x13840ce14b054840405a0831928524782107⟩,
  ⟨7461399, 0x411a04308583ac48e2e702580247821e3⟩,
  ⟨7461415, 0x10404608d026891c29200b153802434a381⟩,
  ⟨7461427, 0x19c04e14b080842c48e0eb056812c6ca245⟩,
  ⟨7461429, 0x14840ce029056891c54e0830b58b9c012107⟩,
  ⟨7461430, 0x14840ce029080891c15a0eb173812c3d22a3⟩,
  ⟨7461526, 0x138411a02703284941ce16b0548d9464a3a1⟩,
  ⟨7481819, 0x138488602d05081b408e22910285ac4061a1⟩,
  ⟨7482599, 0x48863a514384ac14e2290058514502083⟩,
  ⟨7482605, 0x14840c60811d280ac7c62290b585144c21a7⟩,
  ⟨7482683, 0x13848860a101381b445216b023881434e203⟩,
  ⟨7482731, 0x138488602b03682944520e909585ac34e261⟩,
  ⟨7482823, 0x138488602d036829c1d216b02388a440a1a1⟩,
  ⟨7482827, 0x138488606d016829c1d22290b5811c40a1a1⟩,
  ⟨7482829, 0x138488608103680b445216b0958a044061a1⟩,
  ⟨7482830, 0x138488608101681b42d622902388144061a1⟩,
  ⟨7485803, 0x138488602500281b4096047074861440a267⟩,
  ⟨7489339, 0x110c0da0430658a9c05204d12283a42561a7⟩,
  ⟨7493175, 0x110c0460411828a9c48a04d04384ac4421a7⟩,
  ⟨7493179, 0x110c9c2029033840448a0ad02583ac486145⟩,
  ⟨7493235, 0x14840ce043014838474a2450258f8c486145⟩,
  ⟨7497019, 0x138488602505081b4452267023881434e145⟩,
  ⟨7497067, 0x138488602b03682944520e913384ac2ca1a7⟩,
  ⟨7500139, 0x138488602b036829c24204502587a440a321⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part025Safe : Family 0 11 even13Part025 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part026 : List Profile := [
  ⟨7500855, 0x1040464430068a9c09a12b1338124446301⟩,
  ⟨7500859, 0x1484142029033840454e3a51f187a45c21a7⟩,
  ⟨7500891, 0x14840c602b0538a9c01a3e302281243d2321⟩,
  ⟨7500907, 0x14840c602b153811414e3a51f185043d2321⟩,
  ⟨7500915, 0x14841c202b0338a9c74a0a71f187a4282321⟩,
  ⟨7507655, 0x138488602b05681a41d616b192848c34e221⟩,
  ⟨7510583, 0x10404608d0858c1464a2e7004802c3c6089⟩,
  ⟨7511131, 0x110c9c204301581a41ca04b0958c0c4ca1e5⟩,
  ⟨7513549, 0x138410244301681b44ce2290b0849c40a1e5⟩,
  ⟨7516525, 0x138488602b03688a414e12107187a440a301⟩,
  ⟨7517275, 0x110c08602b034811450e12b1d2812c4ce1e5⟩,
  ⟨7524919, 0x8c11a101026819460a3250568914292243⟩,
  ⟨7525467, 0x110c08602b06081a419604b14387a44ca323⟩,
  ⟨7525911, 0x49c20430468b9c1d612b0f48a144821a7⟩,
  ⟨7529563, 0x110c08602b034813408a3a513384ac64a1a7⟩,
  ⟨7537591, 0x1048020230a58e943923e3004870410e143⟩,
  ⟨7538407, 0x480214b1d287247c6005022821410e1a7⟩,
  ⟨7538535, 0x100405614b14381b47c62470028484106201⟩,
  ⟨7538542, 0x138488640101581b415a12306288841d21a7⟩,
  ⟨7539515, 0x138404e14b20081b415a36508083a420a201⟩,
  ⟨7539607, 0x1048021c90038e9404e2091f180242061a3⟩,
  ⟨7539611, 0x1384886401036809c15a009074831420a201⟩,
  ⟨7539613, 0x138488640101381b415200906283a44021a9⟩,
  ⟨7542375, 0x10405614b143891c0961211f183ac3d2221⟩,
  ⟨7543351, 0x1384082443011812c0122a113287a410e147⟩,
  ⟨7543355, 0x14840ce027021838448e4011f184144ca243⟩,
  ⟨7545271, 0xb44121c9036810c01a0e104584244ce205⟩,
  ⟨7545307, 0x138488602d036829c1d23e1114811c342165⟩,
  ⟨7546215, 0x10450e14b0158e9445212b04583a430e141⟩,
  ⟨7546219, 0x138404a14b200829c0da0e91f1830c4461a7⟩,
  ⟨7546221, 0x138488602b04081b4452121133881428a1a7⟩,
  ⟨7546222, 0x138405614b20081b414e36502284ac28a141⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part026Safe : Family 0 11 even13Part026 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part027 : List Profile := [
  ⟨7547063, 0x20808c2961c9006821458a3e1081841e047019⟩,
  ⟨7547195, 0x1384886027036810c802047071889440a203⟩,
  ⟨7547287, 0x10441202d0e4801c01a0851a18f8c0161c1⟩,
  ⟨7547291, 0x148404e06d006828c8020470038f8c406225⟩,
  ⟨7547293, 0x138488602d06081b41524010b2880c3521c1⟩,
  ⟨7547315, 0x148405a06d00280348020470038f8c206203⟩,
  ⟨7547321, 0x14840da02705480348023e3080801c44a203⟩,
  ⟨7548203, 0x110c04a0a50368a1c4520e9006811c4ce205⟩,
  ⟨7550055, 0x138429602b033829c256401041822c092301⟩,
  ⟨7550059, 0x18c29602b143829c08a3e32008e94282145⟩,
  ⟨7550061, 0x138410214b015819c802141095822c602265⟩,
  ⟨7550062, 0x138429602b033829c80212b0418d94092145⟩,
  ⟨7551031, 0x49c20e10a5810c11604b1338c0428e2e3⟩,
  ⟨7551035, 0x148414202703380342023e32008a84602265⟩,
  ⟨7553851, 0x148404a06d002832c54e0091228f8c1d2143⟩,
  ⟨7553907, 0x138488606d02180ac54e0091f083a43c2143⟩,
  ⟨7554411, 0x14848020cb03680a414a0e902383147c61a7⟩,
  ⟨7554859, 0x14840da401014829419600906283a47c61a5⟩,
  ⟨7554915, 0x138488606d01482b454e24500485041d21e1⟩,
  ⟨7554922, 0x14840da40101482b419636507483142461a5⟩,
  ⟨7557687, 0x4886043070813448e04b122890c28e265⟩,
  ⟨7557691, 0x1484052067080900400a2470758f8c34a243⟩,
  ⟨7557735, 0x13840ce02b0a5801401204b07585242ce3e1⟩,
  ⟨7557747, 0x19c0560430a5891c09a0eb004812c2923e1⟩,
  ⟨7557750, 0x14840ce02b021900448e1230418f8c486265⟩,
  ⟨7561531, 0x148404a005036832c08e3650748f8454e143⟩,
  ⟨7561563, 0x110c04a04d006829c0da401022811c642205⟩,
  ⟨7561579, 0x148405600506581b42420e91b28a9c7c2143⟩,
  ⟨7561587, 0x138405600503688242420451b28a9c7c2143⟩,
  ⟨7561690, 0x138488602d036829c08e0e91f0868454e103⟩,
  ⟨7562347, 0x18c29602b022900414e2871d285047c6145⟩,
  ⟨7562539, 0x138488602905281b408e22907485947c21a7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part027Safe : Family 0 11 even13Part027 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part028 : List Profile := [
  ⟨7562571, 0x138488602505383a40da0c31538f8434e223⟩,
  ⟨7562595, 0xac24214b036803408a401143829c7c6145⟩,
  ⟨7562601, 0x13848860a503680a42420e9153888c7c21a7⟩,
  ⟨7562602, 0x138488602b036900414e045095859428a1a7⟩,
  ⟨7565367, 0x40860e10a5813401a1091f085245c6301⟩,
  ⟨7565371, 0x1484086029070819c01a2a71f187a45c6321⟩,
  ⟨7565403, 0x110c086063015813401a0451538f84642265⟩,
  ⟨7565415, 0x48429602b03381341060a71d290047c6321⟩,
  ⟨7565419, 0x18c05614b026811414e1411d290047c6321⟩,
  ⟨7565421, 0x138488602b090819c1062a705387a4646341⟩,
  ⟨7565422, 0x52c056121026819c1063a505390047c6321⟩,
  ⟨7565427, 0x38405614b033813414e3a50a090047c6321⟩,
  ⟨7565430, 0x52c05604d03384841063a505390047c6321⟩,
  ⟨7570103, 0x429640108580141c22471b2840c20a3a1⟩,
  ⟨7570151, 0x411a1c900286246ca08519283ac782141⟩,
  ⟨7570357, 0x138405a06d200852c15a085173840c1d21a1⟩,
  ⟨7570893, 0x148410202d03690043120851f185843861e5⟩,
  ⟨7571143, 0x138480202b04681a415a0eb0428d94302167⟩,
  ⟨7571639, 0x42963a5070842c64a005173802c44a089⟩,
  ⟨7572023, 0x8c29610b1d280140ca2e70808c9444a3c1⟩,
  ⟨7572119, 0x411a007085900448e043004841c7c6105⟩,
  ⟨7572373, 0x138488602d036801c8020ad093840c342203⟩,
  ⟨7573127, 0x1048863a5016801c8021c9042858c3ca1a9⟩,
  ⟨7574071, 0x421614b00284048022471b283ac20a147⟩,
  ⟨7575607, 0x1041c210b013823460a325173802c546089⟩,
  ⟨7575611, 0x2840ce0270a5842c2023a52008d945821a9⟩,
  ⟨7576087, 0x411a10b075891c15a04b0048b9c0161e3⟩,
  ⟨7576103, 0x1484046005033812c48e0090b589945423e3⟩,
  ⟨7576115, 0x13841c2067013852c15a04b0b58d94582265⟩,
  ⟨7576117, 0x8c9c206700284042963251f184144ca303⟩,
  ⟨7576118, 0x148404e067080900448e0ad173820c4ca2a3⟩,
  ⟨7577783, 0x10405a14b006838421608b1928f042062e3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part028Safe : Family 0 11 even13Part028 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part029 : List Profile := [
  ⟨7577819, 0x110c9c202d034830c15204519285844ce3a1⟩,
  ⟨7577831, 0x148405a0691d282a408a325042822c2c23e1⟩,
  ⟨7577837, 0xb411a0690e4848474a005192820c7c6267⟩,
  ⟨7577965, 0x1384056209036829c452365061838c7c2165⟩,
  ⟨7578013, 0x138405a06d051823400e1a1192899c24e3e3⟩,
  ⟨7578029, 0xb410206d00688248021c904285947c61c1⟩,
  ⟨7578037, 0xb40da005080803411a1c90038c944ce3e3⟩,
  ⟨7578041, 0xb488606d00280341c21c9192899c206205⟩,
  ⟨7578061, 0x20405a20903690043921890b082147c61c1⟩,
  ⟨7578073, 0x138488602d036829c1d22291f0849c342165⟩,
  ⟨7578957, 0x138404a08122181b44522670d3849c3ca205⟩,
  ⟨7581751, 0x1040461010a5842c01a2e70f484246023a1⟩,
  ⟨7581755, 0x408614b07080342163651148b843d23a1⟩,
  ⟨7581787, 0x148408602b034803408a0c31b28c947c2265⟩,
  ⟨7581799, 0x148424202b00281a41063a51b28c944ce147⟩,
  ⟨7581803, 0x148405600509081140d200d1b28c947c2265⟩,
  ⟨7581805, 0x148410202b034850464a3a51b2830c28e267⟩,
  ⟨7581806, 0x148404606905385041863a51b290045c2147⟩,
  ⟨7581811, 0x1484056005034848401a0451f18c04686267⟩,
  ⟨7581814, 0x1384056069090829c10608d1b28c943d23a1⟩,
  ⟨7582791, 0x1384886069015829c08a12b02581243ca303⟩,
  ⟨7582795, 0x110c9c2069015829c08a12b02581243ca303⟩,
  ⟨7582797, 0x40938488602b03488a42561e91328c0601700d⟩,
  ⟨7582798, 0x138488602b034811414e12b02581243ca303⟩,
  ⟨7613671, 0x148405a06b045829c01a12b114801c2d6283⟩,
  ⟨7613677, 0x148405a06b114822c14e00d00385ac256283⟩,
  ⟨7613895, 0x148405a423035822c14e00709588a42c2283⟩,
  ⟨7615911, 0x1484082423016801c11604b02484945c2147⟩,
  ⟨7616695, 0x8c58e4231a2810c0ce08b0258214542301⟩,
  ⟨7625178, 0x29080b48460a3023812c1ce2c30e28706007025⟩,
  ⟨7625271, 0x104046423163852409a009025851c10e2a1⟩,
  ⟨7625275, 0x138408606716385241c2027025890c586245⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part029Safe : Family 0 11 even13Part029 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part030 : List Profile := [
  ⟨7625334, 0x138458e0670a482b41c20270258914486087⟩,
  ⟨7625430, 0x290908c15a02707584940961850438a86007025⟩,
  ⟨7625626, 0x29082b419612901383ac096245062898e007025⟩,
  ⟨7629651, 0x290908c04e0ad02383ac452165190868e007025⟩,
  ⟨7631574, 0x148484602d05681ac1d608b081849454e1a5⟩,
  ⟨7638727, 0x148405a0ad2118b9c0d20eb192848c2c2221⟩,
  ⟨7644085, 0x1b405a34500282345ce325080803400e267⟩,
  ⟨7644871, 0x148405a0ad2118b9c0d600702488a410a181⟩,
  ⟨7645367, 0xb1c05a2e707081ac21600d002842454a00b⟩,
  ⟨7645415, 0x148405a2e7035848414e423114879c1062a5⟩,
  ⟨7646299, 0x138408602716381a45ce325095839418e267⟩,
  ⟨7646407, 0x148405a0a7035822c25600d00385ac452283⟩,
  ⟨7646661, 0x148405a06d05384ac01a00717385ac4521e5⟩,
  ⟨7653943, 0x2347862a70218b9c05204d03280241d62c3⟩,
  ⟨7653991, 0x138405208d0348b9c15a325091820c2d6361⟩,
  ⟨7654003, 0x13840d20290568b1c5ce0e519285046c6123⟩,
  ⟨7654006, 0x138411a06901482b45ce32509485ac1061e7⟩,
  ⟨7654102, 0x138405a08d17382b40d608515383ac2d6181⟩,
  ⟨7660246, 0x138405a08d03582b41d608b042858448a2a7⟩,
  ⟨7660401, 0x14840da029056908c2422e70718a9c3c2321⟩,
  ⟨7661623, 0x41c20430468b9c01a2a70268c844ce381⟩,
  ⟨7661627, 0xc1422e70148b1c1962a702685ac352321⟩,
  ⟨7661659, 0x10c9c22e701383040d22c711486a4642267⟩,
  ⟨7661671, 0x1384242069173801458e02904188a46c62c3⟩,
  ⟨7661675, 0xb9c00a06916380a4242345006839464a363⟩,
  ⟨7661677, 0x13840d22e70148b1c00a1210728c946c61a9⟩,
  ⟨7661678, 0x13841022e70348b1c0520c30a088a46c62c3⟩,
  ⟨7661683, 0x13841c2069173809c58e0a711485046c62c3⟩,
  ⟨7661686, 0x13840860690708b9c04e2c71148d8c352263⟩,
  ⟨7661750, 0x28c84608d17381ac05a0831a28a9c10a1e7⟩,
  ⟨7661782, 0x14845ce0a3016908c0d60850728a9c3521e7⟩,
  ⟨7661798, 0x14842422e721180b40d60a70728a9c302381⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part030Safe : Family 0 11 even13Part030 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part031 : List Profile := [
  ⟨7734199, 0x138484202d1048f8c08606d003811c382143⟩,
  ⟨7735015, 0x138488642101581ac15a00702484a4442181⟩,
  ⟨7735095, 0x8c842287021882474a3e3032811c4821e1⟩,
  ⟨7735099, 0x138488602521081b415a0e902387844821a7⟩,
  ⟨7735143, 0x148484644101581b415a1290a083a4306221⟩,
  ⟨7735150, 0x148484644101581b415a0c509483a43c2143⟩,
  ⟨7735771, 0x1484882423016828c0da04700386a44061c1⟩,
  ⟨7736123, 0x148488242301382b40da0c509483a4402105⟩,
  ⟨7736179, 0x148488202b21182b40da0e9094860c282201⟩,
  ⟨7736215, 0x1484882423016801c15a047036880410e1a1⟩,
  ⟨7736219, 0x148488242301682b40da04707483144021a1⟩,
  ⟨7736221, 0x148488242301382b40da12906284141d2201⟩,
  ⟨7736551, 0x138488206b16380b414a08500385ac3861a9⟩,
  ⟨7736557, 0x148488208121181ac05a085140858c3ce1a9⟩,
  ⟨7736635, 0x270908404e0431f18b1c08e0e9130869e007011⟩,
  ⟨7736683, 0x148488202b21182940da0e9095861418a1a3⟩,
  ⟨7736733, 0x148488242301683040da0a31408704352203⟩,
  ⟨7736761, 0x148488242301681b414612b003870c346145⟩,
  ⟨7736775, 0x104a4244121180b42560e913085843ce1c3⟩,
  ⟨7736779, 0x290910484602d09583a44c21c30f3858600b003⟩,
  ⟨7736781, 0x148410244121180b40da12b1408704406161⟩,
  ⟨7736782, 0x148410242322080b40da12b140880c2c21c1⟩,
  ⟨7736887, 0x8c8824231438b1c0860651408884256145⟩,
  ⟨7736891, 0x4a4244121182b420222114083ac28a1a7⟩,
  ⟨7736935, 0x1484082441015908c1d612b043888434e183⟩,
  ⟨7736942, 0x13840560632108b1c7c60a5072821c4c21a7⟩,
  ⟨7736947, 0x138488202b03282b458e0e50b584a44c2145⟩,
  ⟨7736950, 0x1484046423220819415a129140821c4421e7⟩,
  ⟨7736989, 0x138404e4410358b1c15a0070b584a420a221⟩,
  ⟨7737031, 0x138488202b03582b458e0070b58214302185⟩,
  ⟨7737038, 0x138488206b0168b1c15a16b0728214502181⟩,
  ⟨7737052, 0x138488206b0168b1c15a16b0728214502181⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part031Safe : Family 0 11 even13Part031 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part032 : List Profile := [
  ⟨7738935, 0x4886421143838460a0ad04384144421e3⟩,
  ⟨7738939, 0x48864e121082b42020eb082888428a243⟩,
  ⟨7738998, 0x1484056423220819c15a121041890c28a265⟩,
  ⟨7739175, 0x1384886023056811c0da04b04387a4486221⟩,
  ⟨7739179, 0x148404a423036811c1d23e3052812c486221⟩,
  ⟨7739181, 0x290809488242303684ac1d21a7110878e00b017⟩,
  ⟨7739182, 0x138488602502382b40da04b07487a4486221⟩,
  ⟨7739190, 0x138488602305681b408e1e9025821c486221⟩,
  ⟨7739194, 0x148404a4230368f8c14a047074812c486221⟩,
  ⟨7739959, 0x1384886041011802401604b160851c4ca1e3⟩,
  ⟨7739963, 0x14840ce043013908c1c23e30258b04486265⟩,
  ⟨7740022, 0x1484882423015819c15a129043820c4ca1e3⟩,
  ⟨7740203, 0x138404a44305681b42520e90258a843d2201⟩,
  ⟨7740218, 0x138488602705681b425216b02583a4542201⟩,
  ⟨7740274, 0x148488202b21182b40da12107486143c61a3⟩,
  ⟨7740471, 0x104882287211840458e0270418b044c2147⟩,
  ⟨7740475, 0x13841420670138b1c8423e308089845821a7⟩,
  ⟨7740526, 0x110c10202b2118a1c0ce12b0258984092145⟩,
  ⟨7740534, 0x1104846287015810c0ce2c7095820c4c2145⟩,
  ⟨7740715, 0x148404a44121182940da047074851c34e261⟩,
  ⟨7740730, 0x138414244101381b44120470b5851c34e261⟩,
  ⟨7741879, 0x110c05a3a51a2810c84206b023801c382143⟩,
  ⟨7742695, 0x14840d602b1d290842420a7022822c54a1a7⟩,
  ⟨7742701, 0x148405a06b211829c242229045820c54a283⟩,
  ⟨7742775, 0x104046287104908474a101045888c40a143⟩,
  ⟨7742823, 0x148404642322081b414e12b0b2888c34e145⟩,
  ⟨7742887, 0x110c05a4210368d1414a08500685941d2223⟩,
  ⟨7742919, 0x110c05a0a7036908468a00d074811c2ca1c1⟩,
  ⟨7743671, 0x1681ac1c22c7021803421208b1338a96053017⟩,
  ⟨7743707, 0x110c05606b1a2829c74a007210830c2c2185⟩,
  ⟨7743719, 0x110c05606b0028e9468a007210821430a161⟩,
  ⟨7743725, 0x110c05606b1d28d1414e0072108614186161⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part032Safe : Family 0 11 even13Part032 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part033 : List Profile := [
  ⟨7743859, 0x148405606d002838401a4211f186142ca203⟩,
  ⟨7743895, 0xb4146047211801c41206d1a288a41161a3⟩,
  ⟨7743923, 0x148405a441036828c08e00d074899c54a1c1⟩,
  ⟨7743943, 0xb408e06d1048d1414e00700688a42d608b⟩,
  ⟨7743955, 0x148405a44102381b414e00d07485ac54a1c1⟩,
  ⟨7744567, 0x1040464e122188a42d612b130869c28a283⟩,
  ⟨7744571, 0x4886043070908c68a229130869c28a283⟩,
  ⟨7744603, 0x2180ac8824231638d141860e50d38986007019⟩,
  ⟨7744615, 0x1049c202322184ac4522810a281244ce1a7⟩,
  ⟨7744619, 0x13840c602b2208b1c14e0e50b5851454a1a7⟩,
  ⟨7744621, 0x8c9c2443031829c45216b0a28a0c54a1a7⟩,
  ⟨7744622, 0x110c0c602b0408e948423450a085144c2185⟩,
  ⟨7744627, 0x48824231638d1414e121072869c502145⟩,
  ⟨7744630, 0x1049c244301583844522670d3851454a049⟩,
  ⟨7744679, 0x138488602d035829410a00711485ac5061a9⟩,
  ⟨7744685, 0x148410202d0358e942d6085114822c5021a9⟩,
  ⟨7744711, 0x14840d602d211829c00e08b09588a42c2283⟩,
  ⟨7744715, 0x14840d6441016829c846007061858c5061a9⟩,
  ⟨7744717, 0x14840d602d211829c00e08b11484ac2c2283⟩,
  ⟨7744718, 0x14840d642322080b414e0e50958124502181⟩,
  ⟨7744739, 0x14840d6441016829c25600d07285ac5021e7⟩,
  ⟨7744741, 0x14840d602d211829c00e12b114822c506161⟩,
  ⟨7744742, 0x13840d602d163908414e08b095820c502163⟩,
  ⟨7744745, 0x14840d6441016829c1ca00d09585ac5021e7⟩,
  ⟨7744748, 0x138410206b0168b1c84208b042858c5021a9⟩,
  ⟨7744791, 0x138488604301383a40da229095869c4ce281⟩,
  ⟨7744819, 0x148404e04321181b44520e90238f8c34e261⟩,
  ⟨7744839, 0x1484056423036822c14e0e911484ac2ca1a7⟩,
  ⟨7744867, 0x110c05606d143908414e00d07284ac2ca145⟩,
  ⟨7744903, 0x104a4202d074803411604711481244ce2a5⟩,
  ⟨7744931, 0x148405a423036829408e2290748f8c2ca1a3⟩,
  ⟨7744963, 0x148488202d036829c08e00d07485ac3822a5⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part033Safe : Family 0 11 even13Part033 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part034 : List Profile := [
  ⟨7744965, 0x148405a06d05383a411612b00685ac452281⟩,
  ⟨7744966, 0x138488602d036829c1d216b02388a43422a5⟩,
  ⟨7746615, 0x1484046101033910414a00d1338a94602283⟩,
  ⟨7746619, 0x48864e107082940922671148a945c21a7⟩,
  ⟨7746670, 0x110c056121143819c74a0a7210820c54a145⟩,
  ⟨7746678, 0x110c056287033829c2423a5041908454a145⟩,
  ⟨7746855, 0x8c8864e1052811c2ca06d133812c602147⟩,
  ⟨7746870, 0x8c9c244305284040da267114869c54a2e1⟩,
  ⟨7747639, 0x110c1c2043033809c8463451508c04096265⟩,
  ⟨7747643, 0x148414206701391042024231508c04352265⟩,
  ⟨7747694, 0x1484056441053819c74a0c30b5820c6022a5⟩,
  ⟨7747702, 0x110c04e0a7090819c68a3a5210820c542301⟩,
  ⟨7747954, 0x138404e06d05388248423e3023838c2ca185⟩,
  ⟨7750459, 0x148484606d014910415a0c509483a43c21a5⟩,
  ⟨7750515, 0x148484604303680ac54e0e91f184a43c2143⟩,
  ⟨7754295, 0x1384886067014840400a421075890c34a323⟩,
  ⟨7754299, 0x1384886043014819c8420eb09486946461e3⟩,
  ⟨7754358, 0x138488604303380a42522a707587a46461a5⟩,
  ⟨7754539, 0x148404a06d21180141d21291538f8c34a201⟩,
  ⟨7754554, 0x1484086029036908c2522a70748f8c34a1e1⟩,
  ⟨7754610, 0x148405642303682b488212907485043c6201⟩,
  ⟨7758195, 0x14840da005014803408e04521085947c6321⟩,
  ⟨7761975, 0x110c20206721180a400a0831a28a9c5c2341⟩,
  ⟨7761979, 0x110c086029070819c01a3451538b843d2341⟩,
  ⟨7762030, 0x1484056121033820c74a4410538a946421e9⟩,
  ⟨7762038, 0x14840560670908e941060a722087a454a321⟩,
  ⟨7762290, 0x138488602b036848414e0450f4812c6422a5⟩,
  ⟨7766711, 0x2342163a5016801484206b1f1801c202105⟩,
  ⟨7766759, 0x138411a02b05691040d60eb04285846c6183⟩,
  ⟨7766965, 0x138488602d03682b4842007042821c3c2105⟩,
  ⟨7767453, 0x13840da02d051908400e3e310482143421c3⟩,
  ⟨7767501, 0x2049c202b03690847c620904283143821a7⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part034Safe : Family 0 11 even13Part034 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part035 : List Profile := [
  ⟨7767751, 0xac15a423220823450e06b003812410a181⟩,
  ⟨7768247, 0x10411a10b173809c00e3a519284046c6089⟩,
  ⟨7768295, 0x148405600522081ac10a3a500385ac30a1a9⟩,
  ⟨7768631, 0x46842c88202721182b42520eb0438416007015⟩,
  ⟨7768679, 0x270910c0560690568c941ca1411b1879e013013⟩,
  ⟨7768691, 0x110c05606908582b464a423075850430a123⟩,
  ⟨7768694, 0x42c0d244101382b48462c7094839410e105⟩,
  ⟨7768727, 0x9c11a007220842c0d60ad1d284a420a16b⟩,
  ⟨7768775, 0x148405644105681ac8460850758584306185⟩,
  ⟨7768787, 0x110c21602b03582b431242109483ac206181⟩,
  ⟨7768790, 0x148488202d035908c15a085075840c20a183⟩,
  ⟨7768945, 0x14840560ad22081b48460e90948504402183⟩,
  ⟨7768981, 0xb414644300381b484610b0938c943521e1⟩,
  ⟨7769179, 0x110c08602b034842c1ca3a5192830c352363⟩,
  ⟨7769287, 0x104a4202d042908c00e2e7192879c2c61a9⟩,
  ⟨7769373, 0x9414208d036908c88210b0958a0434e1e5⟩,
  ⟨7769421, 0x148410202b036910484612b06286143461e5⟩,
  ⟨7769493, 0x138414602d036801c11a12b2108b9c3461e5⟩,
  ⟨7769541, 0x29080b488242309583a42c61e7140868e00b003⟩,
  ⟨7769623, 0x110c04e043032908c50e0eb0958c94502221⟩,
  ⟨7769671, 0x138488602b05681a41d6421091821c34e221⟩,
  ⟨7769683, 0x1484086027034908c5ce12b19283ac4421a7⟩,
  ⟨7769686, 0x148408602721181a45ce12b0758c9434e221⟩,
  ⟨7769735, 0x104a42441016908c1d60850b18a043521e5⟩,
  ⟨7769749, 0x28c05a06b220908c11a00708584ac20a1e7⟩,
  ⟨7769795, 0x14840560ad035910484616100384a44421e7⟩,
  ⟨7769797, 0x14840560ad03591048460070b084a43ce221⟩,
  ⟨7769798, 0x148405644105681ac31216b04283943ce1a7⟩,
  ⟨7769809, 0x14840560ad035910484600709485844421e7⟩,
  ⟨7769812, 0x148405644105681ac1ca1890b582143ce1a7⟩,
  ⟨7774391, 0xb40d60050468e9420210b0418b9c8422a5⟩,
  ⟨7774427, 0x148405606b1d2910414e0c302285846c62a5⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part035Safe : Family 0 11 even13Part035 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part036 : List Profile := [
  ⟨7774439, 0x14840561210358e948820a70228d8c54a181⟩,
  ⟨7774445, 0xac11a3450358e94882121053801c6c6181⟩,
  ⟨7774645, 0x138405a06d051910c24e4210748a94382143⟩,
  ⟨7775323, 0x110c0560690538d1408a049211830c64a1a7⟩,
  ⟨7775431, 0xac14e287046801c0d612b0068124116421⟩,
  ⟨7775435, 0x110c14e02b00381ac50e42302484ac452181⟩,
  ⟨7775437, 0x148410202d03591048461630428a0c54a181⟩,
  ⟨7775438, 0x20405608d1d28a1c0d6161210822c10a2a5⟩,
  ⟨7775685, 0x138405a06d053823400e4210b0849c7c61e5⟩,
  ⟨7782967, 0x8c11a005032908c20210b1538b9c6c2323⟩,
  ⟨7783015, 0x234052069026908c15a44107584a410e1a5⟩,
  ⟨7783027, 0x110c086029034811484604d19284a434a381⟩,
  ⟨7783030, 0x234052069026908c15a44109483ac10e1a5⟩,
  ⟨7783094, 0x8c11a04d05181ac74a2a70428d8c7c61a5⟩,
  ⟨7783126, 0x138411a02b05181ac10a4210738f8c6c2181⟩,
  ⟨7783142, 0x138411a02905681ac2460eb17385846c62a7⟩,
  ⟨7783281, 0x148405206d056908c54e0e90a087842522e7⟩,
  ⟨7790647, 0x10420208d014820c84604d1738a9c6c2323⟩,
  ⟨7790651, 0x948400a1010658b9c64a2671528d8600f00d⟩,
  ⟨7790683, 0x10c88602b03480341860451a28c946c2267⟩,
  ⟨7790695, 0x138424244301580140d20831148d844ce323⟩,
  ⟨7790699, 0x110c056045034829c282345061908c64a361⟩,
  ⟨7790701, 0x2049c202b04681a42820c31928d847c6267⟩,
  ⟨7790702, 0x138405644303485041860a70228c946c6381⟩,
  ⟨7790707, 0x110c0560e103480142823a51a288a4642267⟩,
  ⟨7790710, 0x138405606904684841060a70458c946c6381⟩,
  ⟨7790774, 0x28c11a06b211813405a083173821454e381⟩,
  ⟨7790798, 0x20405608d0b081340d642322082146c22a5⟩,
  ⟨7790806, 0x14840560a3035811474a08522086046c62a5⟩,
  ⟨7790810, 0x148405606b053830c2c244102286246c6381⟩,
  ⟨7790812, 0x14840560c1035908c14e4410c0840c6c22a5⟩,
  ⟨7790822, 0xac24208d02681ac8460a704191046c22a5⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part036Safe : Family 0 11 even13Part036 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part037 : List Profile := [
  ⟨7790828, 0xac11a1210358d148460a7220839c302361⟩,
  ⟨7790961, 0x138400a44303680a41c612711485946c6323⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part037Safe : Family 0 11 even13Part037 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Group0 := even13Part000 ++ even13Part001
private theorem even13Group0Safe : Family 0 11 even13Group0 := appendFamilies even13Part000Safe even13Part001Safe

private def even13Group1 := even13Part002 ++ even13Part003
private theorem even13Group1Safe : Family 0 11 even13Group1 := appendFamilies even13Part002Safe even13Part003Safe

private def even13Group2 := even13Group0 ++ even13Group1
private theorem even13Group2Safe : Family 0 11 even13Group2 := appendFamilies even13Group0Safe even13Group1Safe

private def even13Group3 := even13Part004 ++ even13Part005
private theorem even13Group3Safe : Family 0 11 even13Group3 := appendFamilies even13Part004Safe even13Part005Safe

private def even13Group4 := even13Part007 ++ even13Part008
private theorem even13Group4Safe : Family 0 11 even13Group4 := appendFamilies even13Part007Safe even13Part008Safe

private def even13Group5 := even13Part006 ++ even13Group4
private theorem even13Group5Safe : Family 0 11 even13Group5 := appendFamilies even13Part006Safe even13Group4Safe

private def even13Group6 := even13Group3 ++ even13Group5
private theorem even13Group6Safe : Family 0 11 even13Group6 := appendFamilies even13Group3Safe even13Group5Safe

private def even13Group7 := even13Group2 ++ even13Group6
private theorem even13Group7Safe : Family 0 11 even13Group7 := appendFamilies even13Group2Safe even13Group6Safe

private def even13Group8 := even13Part009 ++ even13Part010
private theorem even13Group8Safe : Family 0 11 even13Group8 := appendFamilies even13Part009Safe even13Part010Safe

private def even13Group9 := even13Part012 ++ even13Part013
private theorem even13Group9Safe : Family 0 11 even13Group9 := appendFamilies even13Part012Safe even13Part013Safe

private def even13Group10 := even13Part011 ++ even13Group9
private theorem even13Group10Safe : Family 0 11 even13Group10 := appendFamilies even13Part011Safe even13Group9Safe

private def even13Group11 := even13Group8 ++ even13Group10
private theorem even13Group11Safe : Family 0 11 even13Group11 := appendFamilies even13Group8Safe even13Group10Safe

private def even13Group12 := even13Part014 ++ even13Part015
private theorem even13Group12Safe : Family 0 11 even13Group12 := appendFamilies even13Part014Safe even13Part015Safe

private def even13Group13 := even13Part017 ++ even13Part018
private theorem even13Group13Safe : Family 0 11 even13Group13 := appendFamilies even13Part017Safe even13Part018Safe

private def even13Group14 := even13Part016 ++ even13Group13
private theorem even13Group14Safe : Family 0 11 even13Group14 := appendFamilies even13Part016Safe even13Group13Safe

private def even13Group15 := even13Group12 ++ even13Group14
private theorem even13Group15Safe : Family 0 11 even13Group15 := appendFamilies even13Group12Safe even13Group14Safe

private def even13Group16 := even13Group11 ++ even13Group15
private theorem even13Group16Safe : Family 0 11 even13Group16 := appendFamilies even13Group11Safe even13Group15Safe

private def even13Group17 := even13Group7 ++ even13Group16
private theorem even13Group17Safe : Family 0 11 even13Group17 := appendFamilies even13Group7Safe even13Group16Safe

private def even13Group18 := even13Part019 ++ even13Part020
private theorem even13Group18Safe : Family 0 11 even13Group18 := appendFamilies even13Part019Safe even13Part020Safe

private def even13Group19 := even13Part021 ++ even13Part022
private theorem even13Group19Safe : Family 0 11 even13Group19 := appendFamilies even13Part021Safe even13Part022Safe

private def even13Group20 := even13Group18 ++ even13Group19
private theorem even13Group20Safe : Family 0 11 even13Group20 := appendFamilies even13Group18Safe even13Group19Safe

private def even13Group21 := even13Part023 ++ even13Part024
private theorem even13Group21Safe : Family 0 11 even13Group21 := appendFamilies even13Part023Safe even13Part024Safe

private def even13Group22 := even13Part026 ++ even13Part027
private theorem even13Group22Safe : Family 0 11 even13Group22 := appendFamilies even13Part026Safe even13Part027Safe

private def even13Group23 := even13Part025 ++ even13Group22
private theorem even13Group23Safe : Family 0 11 even13Group23 := appendFamilies even13Part025Safe even13Group22Safe

private def even13Group24 := even13Group21 ++ even13Group23
private theorem even13Group24Safe : Family 0 11 even13Group24 := appendFamilies even13Group21Safe even13Group23Safe

private def even13Group25 := even13Group20 ++ even13Group24
private theorem even13Group25Safe : Family 0 11 even13Group25 := appendFamilies even13Group20Safe even13Group24Safe

private def even13Group26 := even13Part028 ++ even13Part029
private theorem even13Group26Safe : Family 0 11 even13Group26 := appendFamilies even13Part028Safe even13Part029Safe

private def even13Group27 := even13Part031 ++ even13Part032
private theorem even13Group27Safe : Family 0 11 even13Group27 := appendFamilies even13Part031Safe even13Part032Safe

private def even13Group28 := even13Part030 ++ even13Group27
private theorem even13Group28Safe : Family 0 11 even13Group28 := appendFamilies even13Part030Safe even13Group27Safe

private def even13Group29 := even13Group26 ++ even13Group28
private theorem even13Group29Safe : Family 0 11 even13Group29 := appendFamilies even13Group26Safe even13Group28Safe

private def even13Group30 := even13Part033 ++ even13Part034
private theorem even13Group30Safe : Family 0 11 even13Group30 := appendFamilies even13Part033Safe even13Part034Safe

private def even13Group31 := even13Part036 ++ even13Part037
private theorem even13Group31Safe : Family 0 11 even13Group31 := appendFamilies even13Part036Safe even13Part037Safe

private def even13Group32 := even13Part035 ++ even13Group31
private theorem even13Group32Safe : Family 0 11 even13Group32 := appendFamilies even13Part035Safe even13Group31Safe

private def even13Group33 := even13Group30 ++ even13Group32
private theorem even13Group33Safe : Family 0 11 even13Group33 := appendFamilies even13Group30Safe even13Group32Safe

private def even13Group34 := even13Group29 ++ even13Group33
private theorem even13Group34Safe : Family 0 11 even13Group34 := appendFamilies even13Group29Safe even13Group33Safe

private def even13Group35 := even13Group25 ++ even13Group34
private theorem even13Group35Safe : Family 0 11 even13Group35 := appendFamilies even13Group25Safe even13Group34Safe

private def even13Group36 := even13Group17 ++ even13Group35
private theorem even13Group36Safe : Family 0 11 even13Group36 := appendFamilies even13Group17Safe even13Group35Safe

private def even13 := even13Group36
private theorem even13Safe : Family 0 11 even13 := even13Group36Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Complete : validMasks 23 13 = SparseEnumeration.sparseListed (even13.map Profile.word) := by
  decide +kernel

private def even14Part000 : List Profile := [
  ⟨6003255, 0x421608d021891c5ce009075812c3c63c1⟩,
  ⟨6003259, 0x488610b021891c0960eb0048a84192147⟩,
  ⟨7033703, 0x10404614b0908d9409a24702589144ca147⟩,
  ⟨7220461, 0x148404606b211829c25608b1148a042d21a7⟩,
  ⟨7452855, 0x42960e1006810c2162e70848f0420e301⟩,
  ⟨7461431, 0x411a04d12385241d62a7056802c012105⟩,
  ⟨7562603, 0x138488602b20081140da0a7095859428a1a7⟩,
  ⟨7576119, 0x421608d021891c5ce04b07580243c63c1⟩,
  ⟨7744743, 0x14840d602d211829c00e12b04588a4506161⟩,
  ⟨7744749, 0x14840d602d211829c00e22904584ac506161⟩,
  ⟨7744967, 0x148405a06d05383a411604700685ac4522a5⟩,
  ⟨7769799, 0x1484056441056908c0d600709485843ce221⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Part000Safe : Family 0 10 even14Part000 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even14 := even14Part000
private theorem even14Safe : Family 0 10 even14 := even14Part000Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Complete : validMasks 23 14 = SparseEnumeration.sparseListed (even14.map Profile.word) := by
  decide +kernel

private def odd13Part000 : List Profile := [
  ⟨1423543, 0x818405a1e905584040561291628c843cb02c⟩,
  ⟨1803191, 0x5810c2562671f082147860cb11384843c302c⟩,
  ⟨1805115, 0x10802c256267060889c78602b10080a439302c⟩,
  ⟨1808951, 0x3084ac016101023899c80602b1e1849448b02c⟩,
  ⟨1808955, 0x84ac0460c1133900c0563c3092880c48b02c⟩,
  ⟨1934263, 0x5810c2563e11338f0c10a227065878424302c⟩,
  ⟨1936187, 0x10802c2560c1133889c0563c3100872405302c⟩,
  ⟨1942453, 0x21802c1163650558e0c05a0c91b1848444302c⟩,
  ⟨1947703, 0x818420212b01682ac0563210948b1460702c⟩,
  ⟨1947707, 0x808c18212b0168b940562e10948b1424f02c⟩,
  ⟨2574135, 0x1810c0da08d1d1899c58e265090888438f02c⟩,
  ⟨2574139, 0x468a9c1d60451d1908400e025084819c4c302c⟩,
  ⟨2575927, 0x191840da1011338214092401034891454302c⟩,
  ⟨2575931, 0x1083ac18206d00390842d20691718a8405302c⟩,
  ⟨2581815, 0x1810c54e02d04685a4242401163890c2cb02c⟩,
  ⟨2583607, 0x818405a10103680ac2d22c71228b8c54702c⟩,
  ⟨2583611, 0x808c18202d03685a40562c71718a8c48b02c⟩,
  ⟨2839399, 0x30802c08606d1c2899c2823c3132859c2c702c⟩,
  ⟨2847079, 0x3081b408600d016850470a2c70d3859c60702c⟩,
  ⟨2847083, 0x81b405a385046831c2821091638c142cf02c⟩,
  ⟨2847085, 0x211820408600b01682ac2821670d38c0c64302c⟩,
  ⟨2847086, 0x21185ac1d6045065838c11a1690819004603000⟩,
  ⟨2944279, 0x82b49023e3036818c11a0670548d04503008⟩,
  ⟨2982839, 0x10802c90212b1338f04706101064848c38302c⟩,
  ⟨2991029, 0x21928484616b046832c7c21870a3858c403000⟩,
  ⟨2999143, 0x1080340da1a906585a40ca3e11e1850438b02c⟩,
  ⟨3001623, 0x928415a06d163832c0ce02b04682a4447008⟩,
  ⟨3001627, 0x83ac0da0e1163889c11a0cb0158b8c38702c⟩,
  ⟨3001629, 0x3811c2560eb070920411a0cb0158a845c702c⟩,
  ⟨3026157, 0x1738a9c09608b220828405a0ab0a58a04307000⟩,
  ⟨3038263, 0x18a9c2020872308c9409202b15082a42cb02c⟩,
  ⟨3038267, 0x10800c54e0eb0708e8c0d602b1508a142cb02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part000Safe : Family 1 11 odd13Part000 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part001 : List Profile := [
  ⟨3040567, 0x4810c0da02d04685a458e121182832c68702c⟩,
  ⟨3042359, 0x30802408602d0368b1c2d214b1828d040d302c⟩,
  ⟨3042363, 0x808c18202d03691047462811218d040d302c⟩,
  ⟨3044407, 0x180842022a701685a44122c509481a460302c⟩,
  ⟨3044411, 0x10800c0da0e101685a460a2c503484a464302c⟩,
  ⟨3258551, 0x30810c01602d0f482ac0561290528f0464302c⟩,
  ⟨3267127, 0x818420206d13385a40562c71d0891424b02c⟩,
  ⟨3353915, 0x8a9c18208d20180b4252287090859454302c⟩,
  ⟨3360571, 0x21082341d62a7022801c746025084819c4c302c⟩,
  ⟨3368251, 0x36802418204504680b450e385163819c68702c⟩,
  ⟨3368299, 0x5808c0da045016842418e3852008d8c48702c⟩,
  ⟨3376055, 0x10802c84212b1338e14782101064848c38302c⟩,
  ⟨3378071, 0x908404e08d13387a45ca063052878415302c⟩,
  ⟨3381815, 0x2184ac016267210821c0c6403014849c24b02c⟩,
  ⟨3383735, 0x2180b411a0091c287a468a025143848444b02c⟩,
  ⟨3383771, 0x480b4256385046830468a04b1f0838c1cb02c⟩,
  ⟨3387611, 0x822480602d0f483840c61290748c843cb02c⟩,
  ⟨3388507, 0x808c18212b20180b42520e90348b0c60302c⟩,
  ⟨3452359, 0x2818409a365152889c05a027034869c3c302c⟩,
  ⟨3487927, 0x818405a1010f482ac0561291628c843cb02c⟩,
  ⟨3507127, 0x108f8c01612b1a2889c782063051878405302c⟩,
  ⟨3509143, 0x8f8c04e1e91a28b9410a0630528f043c302c⟩,
  ⟨3514807, 0x1810c15608d1a280b43d2383052889424702c⟩,
  ⟨3515287, 0x180846ca02d1c2842c68a2870c2819c3c302c⟩,
  ⟨3515317, 0x290813411a025016889c7c2129013829430f000⟩,
  ⟨3516183, 0x180846ca0ab016842c7062a50c2819c44302c⟩,
  ⟨3516231, 0x81846ca02d113842c54a3830a1861444302c⟩,
  ⟨3516599, 0x818425602d0808d1415602b1628c0c48b02c⟩,
  ⟨3516823, 0x809c05a3651a282ac11a02b052832448b02c⟩,
  ⟨3516851, 0xb5910c09a36504684a444e025090840c447000⟩,
  ⟨3517719, 0x18f8c15a0470958b9454a08d0c2819c153008⟩,
  ⟨3550439, 0x822c54e44101682ac04e0c70a58a8c30702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part001Safe : Family 1 11 odd13Part001 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part002 : List Profile := [
  ⟨3550445, 0x290822c09a441013831c05a0ab0a5860c547000⟩,
  ⟨3550663, 0x818454e44105580b421214b0348a043c702c⟩,
  ⟨3557179, 0x82341d62a71638e8c4ca02508484842c702c⟩,
  ⟨3561015, 0x1810c64a06d1d18b1c10a26505380a448302c⟩,
  ⟨3561019, 0x10800c1d606d163842c2d22650908d0c1cf02c⟩,
  ⟨3568695, 0x1808420202d1538a1c1561290348b1460302c⟩,
  ⟨3568699, 0x10800c1c22a701685a41d206916284a460302c⟩,
  ⟨3572663, 0x18f8c80612b046813404e345091819c38302c⟩,
  ⟨3574643, 0x290910c8c204b03182342121490e4868c443000⟩,
  ⟨3574679, 0x28f8c0c2027095900c09a345091849c24b02c⟩,
  ⟨3575239, 0x818454e1a9220889c14a06908482a43c302c⟩,
  ⟨3575495, 0x81848062a70d4842c0562a505286843c702c⟩,
  ⟨3580343, 0x46810c01212b016889c7060251a2889424302c⟩,
  ⟨3581383, 0x818454e02d013852c0d22a5113869c3c302c⟩,
  ⟨3588979, 0x29086a40c608d02491048061090a4880438b000⟩,
  ⟨3596659, 0x114823409602501691840ca12b0a08e0c58b000⟩,
  ⟨3605431, 0x10802c3d2403210899c21606301487842c702c⟩,
  ⟨3606247, 0x10918401626715390041920a3034890428702c⟩,
  ⟨3606327, 0x581848c2043153899c80206703488042c702c⟩,
  ⟨3606331, 0x918411a2a7133900404a0e1072888424b02c⟩,
  ⟨3606375, 0x5918454e08d025899c8020250a0828c44302c⟩,
  ⟨3606382, 0x290910c8c204b0468314296241084839438f000⟩,
  ⟨3607355, 0x280802c842045201823404a0e1122849444702c⟩,
  ⟨3607447, 0x180843d2027210900c4ce029091849c38702c⟩,
  ⟨3607451, 0x280918c88204704683242921c90728424443000⟩,
  ⟨3607453, 0x280918c09a441046832414a0e50e48424403000⟩,
  ⟨3607867, 0x280800c84208d022900c1c22a112285942c702c⟩,
  ⟨3607965, 0x290910c8c208d02683841862a11118784393000⟩,
  ⟨3607993, 0x290910c8c208d02683242960270c1870c2cb000⟩,
  ⟨3608119, 0x30802c4ce421153811c80610b120848424b02c⟩,
  ⟨3608123, 0x191844ce0470428a9c80210b1208a8424302c⟩,
  ⟨3608221, 0x280918c08e08b220830c21614b140849448b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part002Safe : Family 1 11 odd13Part002 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part003 : List Profile := [
  ⟨3610167, 0x8a9c4ce08720190842020630928a1440702c⟩,
  ⟨3610171, 0x91844ce023153818c216401120849440702c⟩,
  ⟨3610230, 0x290812c886461043818c2960a3142898c2cb000⟩,
  ⟨3611191, 0x28080840161010318b940d61671048a145c302c⟩,
  ⟨3611195, 0x290830410e443023900c0d61211708a144c7000⟩,
  ⟨3611291, 0x280918c11604d01381ac192145200848c40f000⟩,
  ⟨3611703, 0x1840454e4610438c9408e02b1708a0415302c⟩,
  ⟨3611707, 0x231830410e2a7192811c24206b1708a04803000⟩,
  ⟨3611833, 0x280822c8c204d17384041921c90c18a04413000⟩,
  ⟨3613111, 0x2180243d208b0168e146c6025143848444b02c⟩,
  ⟨3614007, 0x1810c54e46101682342422870b2890c44b02c⟩,
  ⟨3614055, 0x30802c0862a723080b42961a70b281a448702c⟩,
  ⟨3614903, 0x822c3d202d080818c1562871b18b1448b02c⟩,
  ⟨3615127, 0x80b46ca08b01382941920ab0158d8c48b02c⟩,
  ⟨3615155, 0x2688a48c236501682340ce0250138a1c247000⟩,
  ⟨3615799, 0x30810c01602d1b291842422870b2891454702c⟩,
  ⟨3615803, 0x10918c20202d1b2818c8822810b28914607000⟩,
  ⟨3616023, 0x1808454e10901682ac2962870c28d8c48702c⟩,
  ⟨3616051, 0x290811c8c202d03182342120672008914503000⟩,
  ⟨3617847, 0x10802c2023650168e1404a28709481a460302c⟩,
  ⟨3617851, 0x1085ac20236503180b470a4410b28a14487000⟩,
  ⟨3617902, 0x28085ac096461043831c2960a319081a4413000⟩,
  ⟨3617910, 0x28085ac096087230831c14614b19088240d3000⟩,
  ⟨3618871, 0x10802c20236503180b45ca2870948b8424f02c⟩,
  ⟨3618875, 0x290830405a047043848470a4411628c0450b000⟩,
  ⟨3618971, 0x29080b4116047013830c28a3850949004607000⟩,
  ⟨3618995, 0x8080b41160471b28b9c1863850948a1c583000⟩,
  ⟨3619001, 0x16811c11636506184045ce3850948a1c583000⟩,
  ⟨3717483, 0x290930408a08d06381ac20a0e31918894603000⟩,
  ⟨3726427, 0x29093040c604704481ac2961051828e04507000⟩,
  ⟨3729755, 0x290930408e08d16380ac392105063851c683000⟩,
  ⟨3730523, 0x290930408e089070831c60a1c90948624683000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part003Safe : Family 1 11 odd13Part003 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part004 : List Profile := [
  ⟨3730715, 0x290930408e0e1065823425202b0e48a84507000⟩,
  ⟨3730763, 0x1d293040da045082831c11a2c70e4851c683000⟩,
  ⟨3741415, 0x81843d238513381ac41210b0b385044c302c⟩,
  ⟨3769271, 0x58f840862670958f0c10a22706584843c302c⟩,
  ⟨3773111, 0x10802c4ce1e91c2882420206b031859c3cb02c⟩,
  ⟨3775031, 0x3084ac016101133811c5ca02b1e1859c24b02c⟩,
  ⟨3777461, 0x26081348460ad0468f8404a0270a3861c2c7000⟩,
  ⟨3778875, 0x26085ac84604706082340561471228724447000⟩,
  ⟨3780845, 0x28082b409a089055832468a1410518f843cb000⟩,
  ⟨3781301, 0x26085ac84604d012821c7c20a30a2861c607000⟩,
  ⟨3782711, 0x818420212b01682ac0562c10948f0464302c⟩,
  ⟨3782715, 0xb5830408e02d095821c2423851f08f0c603000⟩,
  ⟨3788059, 0x29083ac08e0e1046832c58e227015870c5c7000⟩,
  ⟨3790903, 0x1930420208703681240562c71708e0415302c⟩,
  ⟨3790907, 0x28083042d608702384842d23c30e48b84647000⟩,
  ⟨3791399, 0x2909304092025043842c05206b0c38f84583000⟩,
  ⟨3812589, 0x290820401a04d01382ac50e14b0168624487024⟩,
  ⟨3812667, 0x231940408e129046832c056067112840c447000⟩,
  ⟨3812715, 0x231820c01a2a7025831420a02d1128a1c313024⟩,
  ⟨3812813, 0x2908034142083026900c05a2870c48784543024⟩,
  ⟨3815787, 0x231940408a0cb04681ac1c61051128a1c603000⟩,
  ⟨3827003, 0x290823408a0eb1638c142d20cb0a5840c2cb000⟩,
  ⟨3827051, 0x2908b1c11a045032832c05a14b18285a42cb000⟩,
  ⟨3830123, 0x231940408a08d01281ac0ca0671128a1c683000⟩,
  ⟨3830839, 0x1810c58e02d036821c2421691828d0c6c302c⟩,
  ⟨3830843, 0x23194040922c7080818c10e2091a1871c547000⟩,
  ⟨3830875, 0x1d2820c9822c7025818c0da0651a1871c50b000⟩,
  ⟨3830891, 0x290820c58e049032831464a4031828584683000⟩,
  ⟨3830899, 0x290840458e02d043812418a4031828d04313000⟩,
  ⟨3867575, 0x5908480608d02687a44ce10103187842c702c⟩,
  ⟨3868391, 0x231818484226702687a42960271208684313000⟩,
  ⟨3868471, 0x5908408640315382344ce025090888424b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part004Safe : Family 1 11 odd13Part004 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part005 : List Profile := [
  ⟨3868475, 0x28085ac842045201823418a067084890438f000⟩,
  ⟨3868519, 0x290930484204b046832c2962610848584403000⟩,
  ⟨3868526, 0x290930484204b046832c29620108483942c7000⟩,
  ⟨3869499, 0x28085ac842045046809470a0670848724443000⟩,
  ⟨3869591, 0x231908c04e08d026899c8020c9052848c383000⟩,
  ⟨3869595, 0x231940484208d023819c1961090e48394443000⟩,
  ⟨3869597, 0x231940484204704683240520e50848724443000⟩,
  ⟨3870011, 0x260908c2d608d02283048020671228594387000⟩,
  ⟨3870109, 0x26088a484608d026809c19202b0528784393000⟩,
  ⟨3870137, 0x290930411a421026852c1920270b2860c387000⟩,
  ⟨3870263, 0x1908c4ce10102382148022e51208a840d302c⟩,
  ⟨3870267, 0x231908408e0c1133821454e14b1208a84313000⟩,
  ⟨3870365, 0x231811c84226706082143d214b140862448b000⟩,
  ⟨3872311, 0x908c202267043900c412063092898c50b02c⟩,
  ⟨3872315, 0x1094042d642120183142161870148494483000⟩,
  ⟨3872359, 0x260812c2d64210438a9c18a14b051861c50b000⟩,
  ⟨3872371, 0x211812c2d6087080899c806063104871c50b000⟩,
  ⟨3872374, 0x260812c2d6421153821c0c614b0518a142cb000⟩,
  ⟨3872483, 0x290930484204d04383242960270c0859450b000⟩,
  ⟨3873335, 0x290810c842087133818c052403142880c24b000⟩,
  ⟨3873339, 0x290811c10e267031840484240314284944c7000⟩,
  ⟨3873435, 0x231908c10a04d061809c64a14512388245c3000⟩,
  ⟨3873847, 0x231810c10e4211538c942420c51708a04393000⟩,
  ⟨3873851, 0x26085ac10e1010238a9c0c606b170900450b000⟩,
  ⟨3873977, 0x231830409a4210438c943d21210e48594503000⟩,
  ⟨3877179, 0x231908c08e0c104680b4802067122888c30b000⟩,
  ⟨3877277, 0x114908c09a08d016832404e40105282ac247000⟩,
  ⟨3877305, 0x231908c08e08d0168324802121013888c48b000⟩,
  ⟨3881015, 0xb5840484606302380b410e3852008c0450b000⟩,
  ⟨3881019, 0xb59304182423023821c2422870e48c84607000⟩,
  ⟨3881145, 0x231908c09a02d061821c04e1452008c0424f000⟩,
  ⟨3884347, 0x29083ac09208d210900c19606708183942cb000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part005Safe : Family 1 11 odd13Part005 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part006 : List Profile := [
  ⟨3884395, 0x290930409608d210819419614b072858c2cb000⟩,
  ⟨3884843, 0x290930411a421024832c296109072880438b000⟩,
  ⟨3884899, 0x260908c2d608d024832c2961091828584403000⟩,
  ⟨3884906, 0x290930411a0490659084296109072880438b000⟩,
  ⟨3887719, 0x28085ac10e04901280a484210b201861c38b000⟩,
  ⟨3891515, 0x21188a40920eb0468094206385033900430b000⟩,
  ⟨3891547, 0x16908c45204b046831c1c63850328614803000⟩,
  ⟨3891563, 0x231908c19602d03282340920e31828614687000⟩,
  ⟨3891571, 0x211823405a22901281240ca385033900430b000⟩,
  ⟨3895351, 0xb584040c602d036812410e4212018d04607000⟩,
  ⟨3895355, 0x28085ac092063080821c0d64031048d04607000⟩,
  ⟨3895387, 0x231820c0c604b01681b458e0651a18a1c6c3000⟩,
  ⟨3895399, 0xb58504846087025828c64a0c70559004683000⟩,
  ⟨3895403, 0x280820c2d604b032831c2c24031e18d04413000⟩,
  ⟨3895405, 0x28085ac14204b04385841c64210b48d0c6c3000⟩,
  ⟨3895406, 0xb5908c096141043828c64a0c70558d04803000⟩,
  ⟨3895411, 0x28085ac20204b04380942c24210b48d0c6c3000⟩,
  ⟨3895414, 0xb5908c0960870a08c941460ab0639004683000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part006Safe : Family 1 11 odd13Part006 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Group0 := odd13Part001 ++ odd13Part002
private theorem odd13Group0Safe : Family 1 11 odd13Group0 := appendFamilies odd13Part001Safe odd13Part002Safe

private def odd13Group1 := odd13Part000 ++ odd13Group0
private theorem odd13Group1Safe : Family 1 11 odd13Group1 := appendFamilies odd13Part000Safe odd13Group0Safe

private def odd13Group2 := odd13Part003 ++ odd13Part004
private theorem odd13Group2Safe : Family 1 11 odd13Group2 := appendFamilies odd13Part003Safe odd13Part004Safe

private def odd13Group3 := odd13Part005 ++ odd13Part006
private theorem odd13Group3Safe : Family 1 11 odd13Group3 := appendFamilies odd13Part005Safe odd13Part006Safe

private def odd13Group4 := odd13Group2 ++ odd13Group3
private theorem odd13Group4Safe : Family 1 11 odd13Group4 := appendFamilies odd13Group2Safe odd13Group3Safe

private def odd13Group5 := odd13Group1 ++ odd13Group4
private theorem odd13Group5Safe : Family 1 11 odd13Group5 := appendFamilies odd13Group1Safe odd13Group4Safe

private def odd13 := odd13Group5
private theorem odd13Safe : Family 1 11 odd13 := odd13Group5Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Complete : validMasks 22 13 = SparseEnumeration.sparseListed (odd13.map Profile.word) := by
  decide +kernel

private def odd12Part000 : List Profile := [
  ⟨374967, 0x80b425608b0808b940561290648b1424f02c⟩,
  ⟨377783, 0x10800c4ce06d0f38f8444e381051848444302c⟩,
  ⟨379799, 0x8f8c15a02703682140c62270528b8c703024⟩,
  ⟨443319, 0x8f8c0da3a30f3822c0c6381051819c44302c⟩,
  ⟨450999, 0x180b408612b045889c7061e70908e843c302c⟩,
  ⟨451479, 0x10800c25602d05584243ce2651d080a424702c⟩,
  ⟨452375, 0x180840da02d2208e8c21218503388846c302c⟩,
  ⟨476087, 0x103081b48021690f380a4246109092c0b205101e⟩,
  ⟨476983, 0x581848c22a7021899c80206903388042c702c⟩,
  ⟨476987, 0x10802c54e0eb21085a404a0691a1819c20702c⟩,
  ⟨478775, 0x818420206d210899c5ca069150890415302c⟩,
  ⟨478779, 0x23083ac04600b06081b40922650348b8c1cf02c⟩,
  ⟨478877, 0x173811c00e0a10f4822c5ca4010f38294247028⟩,
  ⟨483767, 0x2818405a1e902185a48023631a0878430b02c⟩,
  ⟨484247, 0x10800c05a1e91d1908414a36108486143c302c⟩,
  ⟨484663, 0x818405a06d21084042d20691218d0444b02c⟩,
  ⟨485143, 0x180840da02d1d184240523630c2899444302c⟩,
  ⟨485559, 0x80b40c21e908090842d21231a08b1424f02c⟩,
  ⟨485613, 0x21802c3d202d04580ac04a3a31b1869414b02c⟩,
  ⟨486455, 0x818405a10103680ac2d236315089145c702c⟩,
  ⟨486459, 0x808c05a0c10368e8c0563631508a0c48b02c⟩,
  ⟨486935, 0x180840da2e71338e8c056129014898424b008⟩,
  ⟨486939, 0x808c18206d1d180b40563631418a8448b02c⟩,
  ⟨486941, 0x40811c0120e115380ac05a3a31b18a8450702c⟩,
  ⟨644007, 0x3080140da0ad053812444e3230f3828c743028⟩,
  ⟨711771, 0x11830400e3a30758a9c08e2a518281a450302c⟩,
  ⟨742247, 0x10802c0da3a3065899c78614113281942c702c⟩,
  ⟨747757, 0x211802c04602d02482ac0560c90828d845c702c⟩,
  ⟨749927, 0x3081b401602d0a08e8c0920651828d8c64302c⟩,
  ⟨749931, 0x36808c01a02d1d1832c0920651b18c141cb02c⟩,
  ⟨749933, 0x211802c08608701682ac2820c72008c0c64302c⟩,
  ⟨749934, 0x2081b401a0eb06585a42823630518c1444b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part000Safe : Family 1 12 odd12Part000 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part001 : List Profile := [
  ⟨750407, 0x1080b40da3a3006819418e0290c28d8c4cb02c⟩,
  ⟨754615, 0x581840862670958f84786227014848c38302c⟩,
  ⟨755566, 0x208a9c44e1a91f0828401a3c307188842c302c⟩,
  ⟨756539, 0x5899c256085060811444e3e11e1880405302c⟩,
  ⟨759598, 0x410058a9c14206707481ac2ce285053c0b2051026⟩,
  ⟨760375, 0x3084ac4ce00b080811c5ca02b1e184942cf02c⟩,
  ⟨760379, 0x1084ac4ce00b0708b940c63c307484942cf02c⟩,
  ⟨760619, 0x211808c08a00b133889c2060cb1f08a1440302c⟩,
  ⟨847127, 0x81847c64810568d940ce1850e18d0424f008⟩,
  ⟨871837, 0x2908c08e08b0758b94142305054862450302c⟩,
  ⟨878829, 0x218d9401648104580b40560250d2829460702c⟩,
  ⟨885687, 0x10920401612b1338e0c782101064848c38302c⟩,
  ⟨886638, 0x20908c01a2270d48e0c7820c5051888428302c⟩,
  ⟨887611, 0x10908c0162670608b940563c1100819c2c702c⟩,
  ⟨893877, 0x21822c90212b0048e0c05a025090889460702c⟩,
  ⟨899127, 0x818425610101682ac0563210948b1460702c⟩,
  ⟨899131, 0x808c25602d0608b940562e10948b1424f02c⟩,
  ⟨901559, 0x1f1822c90200b02181b41963a1091819c2c702c⟩,
  ⟨901595, 0x684ac04604507583047c22270f38e0434302c⟩,
  ⟨901863, 0x81840da1690d481947c23c3014829c38b02c⟩,
  ⟨901991, 0x908c0c21a90b4828c7420a7014899440302c⟩,
  ⟨901998, 0x692040da0a102482241d63a10a489942c302c⟩,
  ⟨902055, 0x108f8c016481036829c7420a3014832444302c⟩,
  ⟨902557, 0x284ac08a08b0758f8444e0270658f0c38302c⟩,
  ⟨902958, 0x21181840160eb0248f8429222705181a42cb02c⟩,
  ⟨904471, 0x180849420ad036819c0562a50548a04703008⟩,
  ⟨904475, 0x10801c1d60e1095889c1963e10728f0c40b02c⟩,
  ⟨904477, 0x11801c14204724083ac2560e51828b8c70302c⟩,
  ⟨904750, 0x30802c0da48107581242920a313281a45c702c⟩,
  ⟨929005, 0x21801454e44104580b418e0ab16286243c702c⟩,
  ⟨941111, 0x8a9c2020872208c940c616915082a42cb02c⟩,
  ⟨941115, 0x118a9c00e0c1075910408e1691508b8c0d302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part001Safe : Family 1 12 odd12Part001 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part002 : List Profile := [
  ⟨941241, 0x38a9c0460c102391041d61691718a8431302c⟩,
  ⟨943415, 0x1080246ca44101684042d20cb0c28a8c2cb02c⟩,
  ⟨944365, 0x40810c6ca00d016879c60a1410d285a440f02c⟩,
  ⟨945207, 0x3080240862a701691042422810558b8c54702c⟩,
  ⟨945211, 0x808c18202d22081b42d22c51218d040d302c⟩,
  ⟨945325, 0x282040862a722080b42d2189162878c2cb02c⟩,
  ⟨947255, 0x180842022a701685a460a2c509481a42cb02c⟩,
  ⟨947259, 0x10800c1c22a701685a41d22c509481a460302c⟩,
  ⟨951223, 0x11f184ac8c208b013832c2460670e0c0b204101e⟩,
  ⟨952174, 0x2082b454e44100686a4142227034838c2c7020⟩,
  ⟨953147, 0x8f8c5ce461095821419610907288040cf020⟩,
  ⟨953203, 0x10800c4524610d484ac056065014849c24b020⟩,
  ⟨953966, 0x1f181840864610068a9c152069150838c48302c⟩,
  ⟨953974, 0x30918401a12b02586a4706065054850c0d302c⟩,
  ⟨957550, 0x6820c8c22a7050812c3520e9142859c2c302c⟩,
  ⟨957558, 0x3084ac01a46102586a4242323051859c24f02c⟩,
  ⟨957754, 0x1821c08a2291538c941c222707481ac503020⟩,
  ⟨967095, 0x18f8c0da0430458e8c3ce381091819c2c702c⟩,
  ⟨967131, 0x84ac1d6441060822444e3811a1838c30302c⟩,
  ⟨967399, 0x3080140da1a9220812c2d20651c08d0c2c302c⟩,
  ⟨967527, 0x1081b401a1a9220832c74216903285840cf02c⟩,
  ⟨967534, 0x681b48c208905083ac0923a10a485844cb02c⟩,
  ⟨967591, 0x3080147c606d0218e8c3ce0a71c0888438b02c⟩,
  ⟨968093, 0x28204256045075889c7420271c18a9438302c⟩,
  ⟨968494, 0x3081b400e0eb1d191040920e5033842470302c⟩,
  ⟨969319, 0x3081b401a1a9220812c2d214103282a470302c⟩,
  ⟨969326, 0x681b414208902591041d61690a4858474302c⟩,
  ⟨970286, 0x30810c00e06d0758e8c29226515281a44c302c⟩,
  ⟨971118, 0x3680340c204322083ac7460e50338e042c702c⟩,
  ⟨971226, 0x6820c0da04b0608e8c1d64410c0879458702c⟩,
  ⟨972855, 0x184040da4610438c9409202b1618b8415302c⟩,
  ⟨972859, 0x180840da0e107581ac2d22c10158b8c70302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part002Safe : Family 1 12 odd12Part002 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part003 : List Profile := [
  ⟨972910, 0x368034142141025822488216907582a470302c⟩,
  ⟨972918, 0x3081b401a04323086a4242305054869450b02c⟩,
  ⟨973847, 0x301081b48c2325015891c5021c7170c0b2015008⟩,
  ⟨973851, 0x808c1820eb23081b4502305171839c0d302c⟩,
  ⟨973853, 0x11801c14204709591841d602b1508b8c70302c⟩,
  ⟨973870, 0x430038a9c10e0c51d18c1454a069140c0b205100a⟩,
  ⟨973878, 0x1810c10e06d0908c942d23231528a8415302c⟩,
  ⟨973882, 0x3821c1c2049153818c7463251528a841d302c⟩,
  ⟨1161399, 0x30810c05a00b0f482ac0561290528f0464302c⟩,
  ⟨1168055, 0x1081b44ce00b0b481ac202265031859c70302c⟩,
  ⟨1169591, 0x818415a06d08080ac2d21e717082a4703028⟩,
  ⟨1169975, 0x81840da10113385a405606b1d08b0448b02c⟩,
  ⟨1169979, 0x10802c1d606d0b483840c6345132872470302c⟩,
  ⟨1170071, 0x180840da267172842c3ce0a5132848c15302c⟩,
  ⟨1237467, 0x181b405a045113869c1120e10948d8468702c⟩,
  ⟨1237915, 0x10800c0da02d1d18d144ca10b014839444302c⟩,
  ⟨1238475, 0x23036801c18e04d113879c0ca0691a1c0b2051022⟩,
  ⟨1238811, 0x10800c0da02d14384a444e10911280a40d302c⟩,
  ⟨1256763, 0x10800c54e40301684a4212287033849c1cb02c⟩,
  ⟨1263419, 0x2108a9c01602307581142160250b48d0c24b02c⟩,
  ⟨1270235, 0x1808c0da02d1d1811434e1291a0809c60702c⟩,
  ⟨1270683, 0x10800c0da02d1d1838450e1e71a08c0c24702c⟩,
  ⟨1271099, 0x1181b4842009016830408a1691128a8c68302c⟩,
  ⟨1271147, 0x808c54e4210168094212169112890c0d302c⟩,
  ⟨1271579, 0x81b40460c11d180b450e3630728d0448702c⟩,
  ⟨1274075, 0x808c0da02d1d1809c0c61290d38d8460302c⟩,
  ⟨1274523, 0x808c0da3a3016818c252287085898c60302c⟩,
  ⟨1274579, 0x10800c0da3a3016809c2520290d3861c60702c⟩,
  ⟨1278903, 0x5818484212b133810c44e3c1014848c38302c⟩,
  ⟨1280827, 0x584ac842023133830408a2e51e0880424b02c⟩,
  ⟨1280919, 0x908404e1e91338b9410a0630528f043c302c⟩,
  ⟨1284663, 0x95810c016267210821c0c6403014849c24b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part003Safe : Family 1 12 odd12Part003 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part004 : List Profile := [
  ⟨1284667, 0x84ac046267210818c80610b092891440702c⟩,
  ⟨1286583, 0x30813425602d0058d8c7c222708484843c302c⟩,
  ⟨1286619, 0x2684ac01202d0448d8c2122271f0838c0c702c⟩,
  ⟨1287063, 0x10800c05a1e9055842c0523e11a2861444302c⟩,
  ⟨1287067, 0x10800c25602d0148f8444e10b1a283943c302c⟩,
  ⟨1287069, 0x4080b40120450f482ac0522870138d1478302c⟩,
  ⟨1287959, 0x1808454e02d0558f842161850338a9444302c⟩,
  ⟨1287963, 0x108a9c01202d070818c44e2871b1889440b02c⟩,
  ⟨1287965, 0x40811454e00901682ac50e10b112851c54b02c⟩,
  ⟨1288007, 0x818454e02d055819434e2a50c2819c78302c⟩,
  ⟨1288014, 0x38a9c0c20450d4900c0ca0e30d38a9454702c⟩,
  ⟨1290459, 0x87a480608901683840c61290748c843cb02c⟩,
  ⟨1290907, 0x808c25640301683041d21290c3898c60702c⟩,
  ⟨1291355, 0x1822425640307080b40960e909481a464302c⟩,
  ⟨1291799, 0x18084256403016908405210b101829c48702c⟩,
  ⟨1291803, 0x808c25640303180b41d2129085898c60302c⟩,
  ⟨1291805, 0x23050801c54e0ab1f084a414e261151c00a059028⟩,
  ⟨1355207, 0x280846ca02d152889c7060c701381a43c302c⟩,
  ⟨1358007, 0x8d9405a0ab080822c0c61291918b043cb02c⟩,
  ⟨1366199, 0x8f8c0da08708085a43ce06317082a470302c⟩,
  ⟨1370295, 0x8f8c15a06d04584043ce16903182a46c3018⟩,
  ⟨1370343, 0x282b46ca043055822c05a1e7015831c6c3018⟩,
  ⟨1370579, 0x3036822c09a06701584a404e3a10e1c0b2051026⟩,
  ⟨1390775, 0x818405a1e905584040561291908b143cb02c⟩,
  ⟨1409975, 0x1f1802c2560431138d1478208503180a43c302c⟩,
  ⟨1411899, 0x108f8c01612b1138d140c63c1081880405302c⟩,
  ⟨1411991, 0x8f8c04e1e91728d1410a0631e082943c302c⟩,
  ⟨1415351, 0x1f187a401608b172840408e06b031859c3cb02c⟩,
  ⟨1417655, 0x1810c11602d05587a4706363052889424702c⟩,
  ⟨1418135, 0x10800c25602d085889c7c234501486143c302c⟩,
  ⟨1418165, 0x218d9401608b05580b46c6383064848444302c⟩,
  ⟨1419031, 0x1808405a12b0558e0c216225094819c14f02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part004Safe : Family 1 12 odd12Part004 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part005 : List Profile := [
  ⟨1419079, 0x81846ca02d1138e0c2162a50a1861444302c⟩,
  ⟨1419447, 0x818425602d08082ac68a02b162891460702c⟩,
  ⟨1419671, 0x822c05a36501382ac056363052832448b02c⟩,
  ⟨1419699, 0x108d94016101016889c6c6025015888c48b02c⟩,
  ⟨1420567, 0x81847c60ad1b28b9454a0670c2870c24f008⟩,
  ⟨1421495, 0x1082ac05a00b09584040c63230948f0460302c⟩,
  ⟨1423415, 0x818425610101682ac0561291908b1460702c⟩,
  ⟨1423419, 0x808c25602d0608b940561291708b1424f02c⟩,
  ⟨1423511, 0x180b46ca0ab013822c09a02b094829460702c⟩,
  ⟨1423527, 0x280846ca0ab01680ac68a027064879448b02c⟩,
  ⟨1423539, 0x80b420212b0458b940561290648b1424f02c⟩,
  ⟨1423541, 0x21802c05a08b06187a41563630528c8c2cf02c⟩,
  ⟨1423542, 0x1f1810c0160ab0f4822c0c636305282a448b02c⟩,
  ⟨1453287, 0x28a9c88208b02180b48060c7150881c30702c⟩,
  ⟨1453293, 0x2810c8c22a704580b40560c7162881c3c702c⟩,
  ⟨1453511, 0x2918454e08b016812c0560c7032881c44b02c⟩,
  ⟨1460027, 0x91041d62a70118e8c04a069084898424b02c⟩,
  ⟨1463863, 0x1810c64a06d230821c4ca1211a1898438f02c⟩,
  ⟨1463867, 0x191841d62a7024899410a10b0908d0c40702c⟩,
  ⟨1471131, 0x81b404602d0318e8c4ca129013879464302c⟩,
  ⟨1471543, 0x1808420202d1538a1c1562c509481a460302c⟩,
  ⟨1471547, 0x10800c1c22a701685a41d22c509481a460302c⟩,
  ⟨1472023, 0x180840da02d1d1842c252265014829c4c302c⟩,
  ⟨1472027, 0x808c1823a315383a405a129034898460302c⟩,
  ⟨1472029, 0x23050801c54e3a307484a414e261151c0b2005028⟩,
  ⟨1472139, 0x1036822c7460270358a1c0d20290f1c0b200d028⟩,
  ⟨1475511, 0x301084ac8063830138d142460670e0c0b205101e⟩,
  ⟨1477435, 0x180847c612b2018d141ca10b10080a424b02c⟩,
  ⟨1477491, 0x1808435212b2018d14706065090849c24b02c⟩,
  ⟨1477527, 0x1f180140c212b013900c09a345091849c24b02c⟩,
  ⟨1478087, 0x818454e1a9201910414a06908486843c702c⟩,
  ⟨1478343, 0x818454e40322086a42160a505386843c702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part005Safe : Family 1 12 odd12Part005 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part006 : List Profile := [
  ⟨1483191, 0x1095822c70622703184042522250e0c0b205101e⟩,
  ⟨1483671, 0x1808425602d08582ac706345112819c24702c⟩,
  ⟨1484231, 0x28d948c202d063822409638303484243c302c⟩,
  ⟨1484487, 0x280846ca02d055831c04e2a51c18a8c30702c⟩,
  ⟨1484494, 0x208d9400e0a123086a434e2a30a4860c40b02c⟩,
  ⟨1484567, 0x180846ca02d08582ac706185152819c44302c⟩,
  ⟨1484615, 0x81846ca02d23084240521a70c28a8c40302c⟩,
  ⟨1491419, 0x84ac1d60c11c1822444e3a11a2838c30302c⟩,
  ⟨1491639, 0x18f8c04206d0f385a42021231a18e0424b02c⟩,
  ⟨1491687, 0x3080140da1a90b481344ca3450328e842c302c⟩,
  ⟨1491771, 0x181b41d644101181241ca2271c08d0c20702c⟩,
  ⟨1491827, 0x1808435206d22081942d23811a1848424b02c⟩,
  ⟨1491867, 0x180842560eb0708e0c68a2271d0839438302c⟩,
  ⟨1491891, 0x18f8c0da04d042809c68a1691d0848c0cf02c⟩,
  ⟨1492637, 0x95801c0460eb0268e8c1861e7132842c40b02c⟩,
  ⟨1492763, 0x83041d612b22082141ca2271d0881405302c⟩,
  ⟨1495514, 0x184ac09608b0758e8c1c21e7074860470302c⟩,
  ⟨1499319, 0x180847c60ad036828c2421e70b48d84687018⟩,
  ⟨1499355, 0x36812c01202d04583840c63a30d3879c6c302c⟩,
  ⟨1499367, 0x281840da1a9025819468a3830b4858474302c⟩,
  ⟨1499373, 0x28d940960eb050822c1561e70b0869c6c302c⟩,
  ⟨1499507, 0x181b411202d032812444e3831a2848474302c⟩,
  ⟨1499571, 0x10802405a12b220809444e1210138d8468702c⟩,
  ⟨1499603, 0x81b405a089031819c7460650d38d146c302c⟩,
  ⟨1499799, 0x81840da02d0858e8c3ce0a5132848c68302c⟩,
  ⟨1499803, 0x81b41d608b03183847462870f384946c302c⟩,
  ⟨1499805, 0x4084ac01202d02682ac3ce0e1132829c74302c⟩,
  ⟨1499847, 0x281840da461016812c0ca0a70d38d8458b02c⟩,
  ⟨1499854, 0x2080141d60a1036918414e1a70e28d8458b02c⟩,
  ⟨1499859, 0x1808425602d1d1850c2162650f3848c68302c⟩,
  ⟨1499862, 0x48d943524610268214216143063899414f02c⟩,
  ⟨1499866, 0x231812c2560eb045830c8821070a48e84343000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part006Safe : Family 1 12 odd12Part006 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part007 : List Profile := [
  ⟨1499868, 0x568f8c09a12b230830c1160e11d08714347000⟩,
  ⟨1499987, 0x10800c0da02d0858e8c68a185014899444302c⟩,
  ⟨1500051, 0x181b405a08b026842c7462870f3819c24702c⟩,
  ⟨1500695, 0x180840da02d230842c58a029132829c48302c⟩,
  ⟨1500699, 0x808c18206d23080b458a265034890468302c⟩,
  ⟨1500701, 0x23050801c1562a705389844ca1291d0c00a059028⟩,
  ⟨1500807, 0x3080140da02d23081342162650538b1448302c⟩,
  ⟨1500811, 0x1036822c746287085879c3060290e2c0b200d028⟩,
  ⟨1500813, 0x4080146ca02d05581342161e7143829c3c702c⟩,
  ⟨1500814, 0x20801c1420eb055910454e0a5162829c54702c⟩,
  ⟨1500947, 0x10800c05a12b220842c746185100819c68302c⟩,
  ⟨1508279, 0x10802c3d2403210899c21606301487842c702c⟩,
  ⟨1509095, 0x10802c3d2403210899c04a0a301481a448302c⟩,
  ⟨1509175, 0x5818454e04320190844ce06703488042c702c⟩,
  ⟨1509179, 0x153802c806421133808c08a025085888424b02c⟩,
  ⟨1509223, 0x30802c54e403210810c4ce06703488042c702c⟩,
  ⟨1509230, 0x208a9c016403210899c18a10b03388842c302c⟩,
  ⟨1510203, 0xb0119084806045012842c48a125111c0aa05102c⟩,
  ⟨1510295, 0x180843d2421013899c806029093848c38702c⟩,
  ⟨1510299, 0x180843d24611339004216029072870c3c302c⟩,
  ⟨1510301, 0x282043d2421133811c80610b072891438702c⟩,
  ⟨1510637, 0xb5822c3d2421050900c09a007052881c307028⟩,
  ⟨1510715, 0x301190848060451228a84206223093c0aa05102c⟩,
  ⟨1510813, 0x4091844521e900381141c24010938a0448b028⟩,
  ⟨1510841, 0x1191843d216b0038114182401111849c48b028⟩,
  ⟨1510861, 0x28204452421153812c8061051038a04303028⟩,
  ⟨1510967, 0x191844ce2a7042811c80210b090890454302c⟩,
  ⟨1510971, 0x1899c54e421201811c10a10b120848454302c⟩,
  ⟨1511069, 0x2820408e2672108a9c80610b130848c24b02c⟩,
  ⟨1511132, 0x173899c8821e9023900c1860850828a04293000⟩,
  ⟨1513015, 0x108a9c8c200b133840480202512084940d302c⟩,
  ⟨1513019, 0x91844ce2a701190040c610b120849440702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part007Safe : Family 1 12 odd12Part007 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part008 : List Profile := [
  ⟨1513078, 0x208a9c01626720190842020c512084940d302c⟩,
  ⟨1514039, 0x2100584045ca02501581ac2ce285170c0aa059028⟩,
  ⟨1514043, 0x101183045ca06b0c3859c1d2285160c0aa059028⟩,
  ⟨1514139, 0x180843d226707090045ca06b091880c3cb02c⟩,
  ⟨1514551, 0x18a9c202461192821c08e02b1708a0415302c⟩,
  ⟨1514555, 0x108a9c8c232500383840c62e10b38a041d302c⟩,
  ⟨1514681, 0x5822c64a0c10f4908408e4030a2848c1cf02c⟩,
  ⟨1515959, 0x181343d202d04582ac6c6101143848c44b02c⟩,
  ⟨1516439, 0x80b43d2403013822c50e363014818c3c302c⟩,
  ⟨1516855, 0x818454e02d230840450e0690b2889448702c⟩,
  ⟨1516903, 0x108a9c01602d210900c0ca0c703381a42cb02c⟩,
  ⟨1517335, 0x1808454e02d05584248020671b1861444302c⟩,
  ⟨1517383, 0x818405a36505584240523630c2869c48702c⟩,
  ⟨1517751, 0x87a411602d08082ac50e0631b1891458b02c⟩,
  ⟨1517805, 0x5810c11636523080b419202b0d2829440f02c⟩,
  ⟨1517975, 0x80b46ca08b01382941920ab0158d8c48b02c⟩,
  ⟨1518003, 0x1087a401602d080900c04a02b1b1891444702c⟩,
  ⟨1518359, 0x180846ca02d03382ac2122870c28d8c48b02c⟩,
  ⟨1518647, 0x8184202365016918450e1651228a840d302c⟩,
  ⟨1518651, 0x808c6ca02d060918450e16515089140d302c⟩,
  ⟨1518701, 0x21808c01636501680ac18e2e51b1859448702c⟩,
  ⟨1518871, 0x818405a36508482ac0ce2870c28d8c48b02c⟩,
  ⟨1518899, 0x10800c6ca46101684240560671228a0424f02c⟩,
  ⟨1519127, 0x180846ca02d21082ac05210b053898448702c⟩,
  ⟨1519131, 0x808c18236523080b430e287150849c48b02c⟩,
  ⟨1519133, 0x11811c0120a115380b48060a71438d8c54302c⟩,
  ⟨1519196, 0x231899c6ca00902382148820c70a4842c54300c⟩,
  ⟨1520283, 0x808c3d202d201818c1d20270948c843cb02c⟩,
  ⟨1520695, 0x108a9c016101016900c50e02509481a460302c⟩,
  ⟨1520699, 0x108a9c01602d070900c04a28709481a460302c⟩,
  ⟨1520750, 0x5810c54e325043900c8420e3063858460302c⟩,
  ⟨1520758, 0x20802c54e32508082ac18e401094858460302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part008Safe : Family 1 12 odd12Part008 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part009 : List Profile := [
  ⟨1521175, 0x180846ca0ab0169084216029053898448702c⟩,
  ⟨1521179, 0x808c0c62a720180b41d210b094898460302c⟩,
  ⟨1521181, 0x23050801c54e0ab20084a414e261151c0b2005028⟩,
  ⟨1521238, 0x20802454e267201818c286421085898424b02c⟩,
  ⟨1521719, 0x10802c202365016818c5ca2870948b8424f02c⟩,
  ⟨1521723, 0x118d9401602d060811c5ca02b0948b8450b02c⟩,
  ⟨1521819, 0x8d9405a0c10458b9428a02b0948b0424f02c⟩,
  ⟨1521843, 0x80b420208b0f48b9404a02b0948b143cb02c⟩,
  ⟨1521849, 0x580b418204704587a45ca02b0a28d8c2cf02c⟩,
  ⟨1522199, 0x81846ca02d0558a1c05210b094829c58302c⟩,
  ⟨1522203, 0x808c6ca0630168b9450e129085880c5c302c⟩,
  ⟨1522205, 0x4080246ca04723080b450e029085829c58302c⟩,
  ⟨1620331, 0x4e1006808c08a025113819434e1c9161c0b204901e⟩,
  ⟨1629275, 0x10930400612b07081ac60a0691238b0c40b02c⟩,
  ⟨1632603, 0x81b411202d113838468a02b1d0831c34b02c⟩,
  ⟨1633371, 0x93040460c103680ac2522e30738a0454702c⟩,
  ⟨1633563, 0x808c18206d01684a444e2871128d040d302c⟩,
  ⟨1633611, 0x81b404602d032889c18e02b15288946c302c⟩,
  ⟨1644263, 0x4c103087a409a00b085859c14a0a70d0c0b2045024⟩,
  ⟨1645805, 0x260820401a04d0f48f0c1d2027052859c2c302c⟩,
  ⟨1652973, 0x40803409a1e905580b4056363013859c14b02c⟩,
  ⟨1659623, 0x30908c4ce04d00585a44ca10b0b3850434302c⟩,
  ⟨1661111, 0x26081840da00b026840405606b170859c3cb02c⟩,
  ⟨1661165, 0x21802c0461e91728f0c1d602501582a450702c⟩,
  ⟨1665261, 0x5808c3d204d01680940563630b48b8c20b02c⟩,
  ⟨1665497, 0x1187a40120c102380b45ca363015889444702c⟩,
  ⟨1667309, 0x40810c0161e901682ac6c61670a08c8434f02c⟩,
  ⟨1667813, 0x211801410e16b02682ac4ce0c708589942c3020⟩,
  ⟨1672119, 0x58f840862670958f0c10a22706584843c302c⟩,
  ⟨1674043, 0x10802c4ce12b060889c0563c310080a439302c⟩,
  ⟨1675959, 0x26080140c20430f48c8c0d62030b3879414f02c⟩,
  ⟨1676957, 0x260801c04604d0f483a41860271528f0448302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part009Safe : Family 1 12 odd12Part009 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part010 : List Profile := [
  ⟨1677879, 0x3084ac016101133811c5ca02b1e1859c24b02c⟩,
  ⟨1677883, 0x84ac0460c11338b940563c30b3849440702c⟩,
  ⟨1680285, 0x40802408a02d05587a450e0271a280a478302c⟩,
  ⟨1680309, 0x26802c4ce0850f482ac1862870808f0425302c⟩,
  ⟨1681723, 0x808c18212b016889c68a02b122889424f02c⟩,
  ⟨1683693, 0x21908c10200b05580b46461410b38c043cb02c⟩,
  ⟨1684125, 0x2820409a0ab01684ac7c20271b1848c60302c⟩,
  ⟨1684149, 0x21802c15602d095821c1923230908d1478302c⟩,
  ⟨1685559, 0x818425610101682ac0562c119084a478302c⟩,
  ⟨1685563, 0x1184ac0160c1016811c5ca02b0948f045c302c⟩,
  ⟨1685613, 0x21908c10200d05580b42821a71818b0c2cf02c⟩,
  ⟨1688027, 0x684ac04604d0758f841822271e186841cb02c⟩,
  ⟨1688295, 0x81840da1691f086a40ca3450a08e0438b02c⟩,
  ⟨1689035, 0x1d2930404600702681b404e0c91528e84307014⟩,
  ⟨1690907, 0x1083ac00e0e1036889c19602b1528a0474302c⟩,
  ⟨1691831, 0x26080140c206d1a2828c60a0490918e8458702c⟩,
  ⟨1691867, 0x10930401a1e9070818c0d60e9123879458702c⟩,
  ⟨1691879, 0x281840da04d0b486a468a305032858474302c⟩,
  ⟨1691885, 0x687a409a0a101183ac2d20e90b0879c74302c⟩,
  ⟨1692327, 0x26080140c206d024829c64610b0f3859c38b02c⟩,
  ⟨1693751, 0x260800c20206d04381240563451608e0415302c⟩,
  ⟨1693755, 0x10800c1c206d07585a4056345160872470302c⟩,
  ⟨1693805, 0x211810c10200d0b4838c1d63050b08e8458702c⟩,
  ⟨1694247, 0x81840da16913380ac2160290358b042cf02c⟩,
  ⟨1694251, 0x10908c0160250b483ac21602b01487245c302c⟩,
  ⟨1694253, 0x211808c08600b01285a41d602b0548e045c302c⟩,
  ⟨1694254, 0x4100581b4142169035899414e3810b3c0b205100a⟩,
  ⟨1715437, 0x270918c01a023026809c34e0250c4878c153024⟩,
  ⟨1715515, 0x808c54e403094830405a02b0938a8444702c⟩,
  ⟨1715563, 0x930404622915380940ca02b1128a8c2c7024⟩,
  ⟨1715661, 0x4080144522a702582ac05a1050d3862444b024⟩,
  ⟨1718635, 0x270808c01a0cb022900c1d206b0328b0450b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part010Safe : Family 1 12 odd12Part010 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part011 : List Profile := [
  ⟨1719111, 0x270808401a02b03582ac216029063891c58302c⟩,
  ⟨1726179, 0x10803454e3251d181ac04a2650a081944c302c⟩,
  ⟨1729851, 0x808c0da12906080b42d23051a183946c302c⟩,
  ⟨1729899, 0x930404606d114819444a0c718281a41cf024⟩,
  ⟨1732971, 0x81b40460eb0358e8c18e30508483946c302c⟩,
  ⟨1733687, 0x301084040da06b1d18a1c0d2321121c0b2051016⟩,
  ⟨1733691, 0x2100181b41c23a30358a1c0d2321121c0b2051016⟩,
  ⟨1733723, 0x101181b41823a3035869c0d2321121c0b2051016⟩,
  ⟨1733739, 0x10118a9c746065035809434e069180c0b2051016⟩,
  ⟨1733747, 0x101036803410e06b0248e8c0c63051b0c0b2051016⟩,
  ⟨1733865, 0x2708e9404600d0138e8c04a0490c4878c1cf024⟩,
  ⟨1737655, 0xa061095900c09a027053878424b02c814408a04901e⟩,
  ⟨1739579, 0x2100184ac68a22708583940522010e4c0b2051022⟩,
  ⟨1739635, 0x10800c35212b20180ac68a029032849c24b02c⟩,
  ⟨1743211, 0x93840460cb07481ac44e10914283942cf02c⟩,
  ⟨1743415, 0x184ac64a101023900c10e323035829c58302c⟩,
  ⟨1743419, 0x184ac64a087023900c0560e10358b844c702c⟩,
  ⟨1743659, 0x9384046025015842c0d62270b3898c44702c⟩,
  ⟨1743674, 0x27088a408e087031900c6461010358b0450b000⟩,
  ⟨1743963, 0x1808c25640302586a41d22a503281a41cf02c⟩,
  ⟨1753563, 0x9580340460eb06081147461e71828e0434302c⟩,
  ⟨1753831, 0x3080140da1a90268d142d22650328e842c302c⟩,
  ⟨1754571, 0x260808c00e06d114832c08a1e71828194743014⟩,
  ⟨1757403, 0x6812c256089075818c74606b07083a470302c⟩,
  ⟨1757547, 0x81b40460cb0758d14206169182839474302c⟩,
  ⟨1757643, 0x6808c08a06d06583ac74606b182809c3cb02c⟩,
  ⟨1757658, 0x11481141120c10368c940d6323113851448f000⟩,
  ⟨1757995, 0x808c0da345075832c2160e51d189942c702c⟩,
  ⟨1758091, 0x808c0da0eb035832c74610907289943cb02c⟩,
  ⟨1758115, 0x9384452087012879c74610313280a43cb00c⟩,
  ⟨1758299, 0x808c18212b0758e8c60a06b0348b0c40b02c⟩,
  ⟨1758411, 0x2300681b40963a301381ac6461830f2c0b200d028⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part011Safe : Family 1 12 odd12Part011 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part012 : List Profile := [
  ⟨1758425, 0x11830401a04b0958e8c1d60e90f386241cf02c⟩,
  ⟨1758859, 0x10118e8c54e027035899440a069120c0b200d028⟩,
  ⟨1770423, 0x590848061e9026899c10a10b052818c3c302c⟩,
  ⟨1771239, 0x30908480600b0f4899c09a10b120850434302c⟩,
  ⟨1771319, 0x10802c8422a7201899c04a121085888424b02c⟩,
  ⟨1771323, 0x210802c046403153899c08a025085888424b02c⟩,
  ⟨1771367, 0x30802c8422a7201810c4ce06703488042c702c⟩,
  ⟨1771374, 0x30908454e403003899c08a067085888434702c⟩,
  ⟨1772347, 0x211802c04626702290045ca025085888424b02c⟩,
  ⟨1772439, 0x1080143d202713390047862e5031888438302c⟩,
  ⟨1772443, 0x1808c3d2267200811c786027172870c24702c⟩,
  ⟨1772445, 0x282043d204513390047862e5013878438702c⟩,
  ⟨1772781, 0x260908c04604d200801c1921050c4859450302c⟩,
  ⟨1772859, 0x10930484600303380ac2122450938a0439302c⟩,
  ⟨1772957, 0x260808c08e0070f490047861090618a0448b02c⟩,
  ⟨1772985, 0x260808c0161e9200811c7860c3111840c48b02c⟩,
  ⟨1773005, 0x260820401a1e91e1900409a0e30828a0430302c⟩,
  ⟨1773111, 0x1908454e267080900c08e0851208a840d302c⟩,
  ⟨1773115, 0x211800c4ce04720082141c22e51208a840d302c⟩,
  ⟨1773213, 0x23808c4ce0070f49004786027172830c48302c⟩,
  ⟨1773276, 0x231908c4ce04d20082141921430828a04313000⟩,
  ⟨1775159, 0x21802c54e421201899c10e025090849450b02c⟩,
  ⟨1775163, 0x10802c54e26720183840c60e91e1890424b02c⟩,
  ⟨1775207, 0x153908401604b201899c10e025051850450b02c⟩,
  ⟨1775219, 0x8a9c842403133821c04a10b09084944c302c⟩,
  ⟨1775222, 0x1810c54e421201899c10e1210928a1434702c⟩,
  ⟨1775331, 0x90843d2403133821c04a02908585844c302c⟩,
  ⟨1776183, 0x21180840161011338b9404a02b142859c24b02c⟩,
  ⟨1776187, 0x10908c016267070818c5ca0e9142859c24b02c⟩,
  ⟨1776283, 0x808c4ce1e9201809c0c60e903589143cb02c⟩,
  ⟨1776695, 0x1908c202087192811c5ca02b1708a0415302c⟩,
  ⟨1776699, 0x10908c00e0e11928b940c60e91708a042cf02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part012Safe : Family 1 12 odd12Part012 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part013 : List Profile := [
  ⟨1776749, 0x21908464a2a7003821c8061410128a045c302c⟩,
  ⟨1776825, 0x3908408e2a7192821c8060c301385145c302c⟩,
  ⟨1776857, 0x6808c8420472018c941861e90828a041cf02c⟩,
  ⟨1776873, 0x6908464a04d20187a404e08701285142c302c⟩,
  ⟨1778589, 0x4080243d204501682ac50e0291b1889421302c⟩,
  ⟨1779949, 0x270803410204b0558d8c04e1410d3869415302c⟩,
  ⟨1780027, 0x10908c01602d060900c0ce02b122849c44702c⟩,
  ⟨1780125, 0x1180243d2047016900c04e0cb0158d8c44702c⟩,
  ⟨1780153, 0x11802c3d2045201908405a0c1111849c48b02c⟩,
  ⟨1780173, 0x211820401a0450168b9420a0e3112869c60702c⟩,
  ⟨1780185, 0x1180343d20c101681145ca363112869c3c302c⟩,
  ⟨1780503, 0x1808484602d0338b94216287112880414f02c⟩,
  ⟨1780507, 0x10800c84602d17290040ce109072849c44302c⟩,
  ⟨1780509, 0x40908c01204501682ac052287112842460702c⟩,
  ⟨1783863, 0x10908c01610103180b45ca287170849c2cf02c⟩,
  ⟨1783867, 0x211808c0160c102380b45ca02b1708a142cf02c⟩,
  ⟨1783917, 0x211810c01a02d043850404a2e52008b0450b02c⟩,
  ⟨1783993, 0x211802c04604701683045ca02b170859c3cb02c⟩,
  ⟨1784025, 0x211808c01a02d201809c18604b0d3849c34b02c⟩,
  ⟨1784041, 0x211803404602701680940962e5015859c3cb02c⟩,
  ⟨1784343, 0x81848460290558a1c05a10b160891c14f02c⟩,
  ⟨1784347, 0x1808c8460470168b9450e10b0c3891c58302c⟩,
  ⟨1784349, 0x40908c012047016900c50e029085829c58302c⟩,
  ⟨1786331, 0x93040462290f48f0c1964010138684247014⟩,
  ⟨1786599, 0x30802c0da2671e185a40ca029200812c2c302c⟩,
  ⟨1787195, 0x11802c1d62a702283047463c318285942c702c⟩,
  ⟨1787243, 0x10908c0160eb06585a460a10307181a468702c⟩,
  ⟨1787321, 0x11802c3d20eb0228f0c2d240101284241cf02c⟩,
  ⟨1787339, 0x9304046229036832c8023c301386043c7014⟩,
  ⟨1787559, 0x280840da26720085a42161e7064860c38f02c⟩,
  ⟨1787619, 0x10802c4ce06d0b490047860650a0832438f02c⟩,
  ⟨1787691, 0x11802c54e4210758e8c04a04908481a438b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part013Safe : Family 1 12 odd12Part013 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part014 : List Profile := [
  ⟨1787747, 0x10908c0160cb1339004216169033858440302c⟩,
  ⟨1787754, 0x41908c2d60cb02483ac80610318286242cb000⟩,
  ⟨1790171, 0x6808c09a06d07583047461e718286043cb02c⟩,
  ⟨1790567, 0x81848462671d18194286265131858450b02c⟩,
  ⟨1790691, 0x211821c09a2670058504192169085900434302c⟩,
  ⟨1794285, 0x4080140860eb0f482ac3ce3431b0858434f02c⟩,
  ⟨1794363, 0x1181b401202d02283042d23051b18d0444b02c⟩,
  ⟨1794395, 0x81b404602d1d1832c2120e5094869c60702c⟩,
  ⟨1794411, 0x1181b401602d02281948423a30638d0460702c⟩,
  ⟨1794419, 0x1081b401602d1d181942423630638c1468302c⟩,
  ⟨1794489, 0x1187a401604501683042d24011b18d043c302c⟩,
  ⟨1794521, 0x11803408a1e901683047461a70f38d843c302c⟩,
  ⟨1798199, 0x10802c0da101016818c2d23050948d8468702c⟩,
  ⟨1798203, 0x10802c0da02d070818c2d23050948d8468702c⟩,
  ⟨1798235, 0x101181b40c63a303281ac34e321181c0b2051016⟩,
  ⟨1798247, 0x30802c0da14101681940923a31828d8c64302c⟩,
  ⟨1798251, 0x10802c0da02d0a0819418e3a31b18c1464302c⟩,
  ⟨1798253, 0x211802c08608701685041560c72008d8460302c⟩,
  ⟨1798254, 0x5908c1060a107581241561611828d8468702c⟩,
  ⟨1798259, 0x1081b4016101016818c74630519084a450b02c⟩,
  ⟨1798262, 0x581b4202325043818c0923a30358c1464302c⟩,
  ⟨1798329, 0x5813405a1e9061821c1c20e90b48d8c68702c⟩,
  ⟨1798361, 0x11803409a02d06187a474602707484a43cb02c⟩,
  ⟨1798377, 0x6821c3d202d012809c2820491d190846c302c⟩,
  ⟨1798727, 0x81848460650168e8c0521a30d3829c60702c⟩,
  ⟨1802679, 0x260802c0c204d0958f8478610909187040cf02c⟩,
  ⟨1802715, 0x1084ac01a1a91f08f0c1960e1113868424702c⟩,
  ⟨1802935, 0x581343d24211338214806025085829424702c⟩,
  ⟨1802983, 0x26081843d200b0268f84786065052868414f02c⟩,
  ⟨1803063, 0x5810c2562670428f840c62271e180a440302c⟩,
  ⟨1803067, 0x584ac08a08513383047c22271e1880405302c⟩,
  ⟨1803111, 0x908c0c21a91f0889c05210b0b1880414f02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part014Safe : Family 1 12 odd12Part014 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part015 : List Profile := [
  ⟨1803118, 0x20908c01a0cb0d48f8444e10b0b1850440302c⟩,
  ⟨1803123, 0x84ac3520851f0818c786227014842440302c⟩,
  ⟨1803159, 0x84ac04e0851338f84786029031889c3c302c⟩,
  ⟨1803163, 0x84ac10a2670608f8478602911383943c302c⟩,
  ⟨1803165, 0x2813410a12b1338f84786027113830c3c302c⟩,
  ⟨1803175, 0x10930484600b1f080a419210b05387842c702c⟩,
  ⟨1803187, 0x581342560851338f842023c3031889c3c302c⟩,
  ⟨1803189, 0x5813410a12b1338f841863c311384043c302c⟩,
  ⟨1803190, 0xb58134842085133900c3d20c30858294403000⟩,
  ⟨1803677, 0x260808c00e04d0958f8478610907283243c302c⟩,
  ⟨1803719, 0x3086a401a421026900c14a1e903281a434302c⟩,
  ⟨1803723, 0x260808c45200715381147c20270648f0c3c3014⟩,
  ⟨1803725, 0x4086a408a0071538f847860a511384243c302c⟩,
  ⟨1803726, 0x2086a401a42120187a40ca0a506581a434302c⟩,
  ⟨1803933, 0x260808c00e04d0958f8404e0c31e188143c702c⟩,
  ⟨1803975, 0x10801454e40321086a419210b0d0890414f02c⟩,
  ⟨1803982, 0x20801c54e1a9201908419206505281a440b02c⟩,
  ⟨1803996, 0x260813415a42306082248020a50c4881424b000⟩,
  ⟨1804055, 0x8a9c10a421201818c216267033898440302c⟩,
  ⟨1804059, 0x83042560851f0899c44e2011e1839405302c⟩,
  ⟨1804061, 0x11801c08a0a1153889c7c22671e1898440302c⟩,
  ⟨1804103, 0x81848461a91f0889c2861c7034842444302c⟩,
  ⟨1804110, 0x211818408a1a90068f8444e10b071839c44302c⟩,
  ⟨1804603, 0x10930484600b01280ac48a1030338f0444702c⟩,
  ⟨1804855, 0x58184256267080811c80602b1e1891424b02c⟩,
  ⟨1804859, 0x584ac046047133830480602b1e1891424b02c⟩,
  ⟨1805079, 0x302384ac10a10b015900c0ce345122c0b2051016⟩,
  ⟨1805083, 0x1811c256085133838444e3e11e1839448b02c⟩,
  ⟨1805085, 0x2382b425642104283844ce0cb1138394783000⟩,
  ⟨1805099, 0x211802c046045065899c2162271f088042c702c⟩,
  ⟨1805107, 0x10802c25626708080940562271e1891439302c⟩,
  ⟨1805113, 0x5808c08e0c1095899c44e02b1e1891439302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part015Safe : Family 1 12 odd12Part015 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part016 : List Profile := [
  ⟨1805114, 0x27085ac08e085210832c44e1210848f04443000⟩,
  ⟨1805169, 0x6811c2561a9042832c44e3e11e1841424302c⟩,
  ⟨1805591, 0x1808498242301584240ce281122849c15302c⟩,
  ⟨1805595, 0x10800c98242301584240ce281122849c39302c⟩,
  ⟨1805597, 0x260808c08a00705084ac7c22a10938a9448b02c⟩,
  ⟨1805645, 0x40811401a1a9153838c20a2271e18f8438702c⟩,
  ⟨1805847, 0x1908c08e26704280a480610b0158a8448302c⟩,
  ⟨1805851, 0x11830408e007095899c80602b1508f0c48b02c⟩,
  ⟨1805853, 0x11811c142007095899c80602b1508f0c48b02c⟩,
  ⟨1805916, 0x260812c15a0c109582248021431e1861c38f000⟩,
  ⟨1806555, 0x6808c09a1e90d483048060e9035848c3cb02c⟩,
  ⟨1806903, 0x84ac202267043818c8063231e1880c24b02c⟩,
  ⟨1806907, 0x84ac182267043900c2420e90928f0c4c702c⟩,
  ⟨1807003, 0x10800c3d226720183a404e06b09180a43cb02c⟩,
  ⟨1807027, 0x899c10e101095900c0c63231e1880c24b02c⟩,
  ⟨1807451, 0x1808c09612b0d4900c0ca0e915281a41cf02c⟩,
  ⟨1807563, 0x808c3520c9153900c0ca0e915286043cb02c⟩,
  ⟨1807577, 0x6808c18204b0d484ac8060e91e1848c1cf02c⟩,
  ⟨1807895, 0x1808498212b21080a4216203092891c14f02c⟩,
  ⟨1807899, 0x808c0c64031338a9c84210b101890424b02c⟩,
  ⟨1807901, 0x2300382848062a7210899c406189120c00a059018⟩,
  ⟨1808011, 0x10801c192403133809c54e0e90a2860c78702c⟩,
  ⟨1808025, 0x11801c18204d0f4900c4ce0e91e1848c4c302c⟩,
  ⟨1808439, 0x184ac202047192821c5ca02b1a28b0415302c⟩,
  ⟨1808443, 0x11802c2560c10238c940d64030158b8448b02c⟩,
  ⟨1808493, 0x211803414204b0d48b941c608714285847c302c⟩,
  ⟨1808919, 0x1808498212b08580a40562030358b8448f02c⟩,
  ⟨1808923, 0x808c18212b133900c0563c3101891424b02c⟩,
  ⟨1808925, 0x40930415a04709580ac68a0290858b04153000⟩,
  ⟨1808935, 0x908c04a26704380ac1460292018a1458302c⟩,
  ⟨1808939, 0x808c8464c10b5809421602b170872448b014⟩,
  ⟨1808941, 0x21908c98200b04380940560291428b8415302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part016Safe : Family 1 12 odd12Part016 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part017 : List Profile := [
  ⟨1808942, 0x61021908c98200b074829c50a245054c0b2015018⟩,
  ⟨1808947, 0x10800c256101133900c0563c3092880c48b02c⟩,
  ⟨1808949, 0x21802c256087012899c2422e51e18f8424b02c⟩,
  ⟨1808950, 0x231908c08e101031821c4ce4011428494587000⟩,
  ⟨1808953, 0x5808c18212b023899c5ca02b1e184942cf02c⟩,
  ⟨1808954, 0x270811c2d608703184048422e51708a14393000⟩,
  ⟨1809431, 0x301084ac64a40301581ac40a2a1122c0b2015008⟩,
  ⟨1809435, 0x10838400e12b0318c948060e91528a8448b02c⟩,
  ⟨1809437, 0x11801c1420470958c940562e51528a8448f02c⟩,
  ⟨1809485, 0x40908c01a04b0d4838c0561051728a1415302c⟩,
  ⟨1809497, 0x60808c00e04b09586a480602b152849c34b02c⟩,
  ⟨1809500, 0x260830415a04b09582241c63450c48c8c393000⟩,
  ⟨1846509, 0x21920400a365045869c05a025150869431302c⟩,
  ⟨1853915, 0x270800c9020230268c1404e1c9111849c24702c⟩,
  ⟨1857191, 0x25080140c206d02181ac4ca0a70b3898c3cb02c⟩,
  ⟨1857719, 0x25080140c206d02680ac0d6027170859c3cb02c⟩,
  ⟨1858010, 0x2708b9c90208b065838408e305072891c387000⟩,
  ⟨1858443, 0x92040da08b06583ac05610b0e4851458302c⟩,
  ⟨1858615, 0x270800c9022e7080821c05604714082a45c301c⟩,
  ⟨1858619, 0x10800c9020e107581b460a0e71718a040d302c⟩,
  ⟨1858717, 0x270801490204d04582841d20a9091879454302c⟩,
  ⟨1858727, 0x292840c206d02681ac60a027034859c50702c⟩,
  ⟨1858733, 0x270801409a0a1015821c3ce16910382a45c302c⟩,
  ⟨1858741, 0x270801409a08b061879c1463050b4859c24f02c⟩,
  ⟨1858745, 0x270801c09a0c1043879c2d23050908b8c24f02c⟩,
  ⟨1861869, 0x40810c6ca00d0f38c1405a1410b4869440f02c⟩,
  ⟨1862711, 0x818490210101681b450e341162890c0d302c⟩,
  ⟨1862715, 0x1192046ca00906080b408e02b1a08a0454702c⟩,
  ⟨1862829, 0x28d9414208b024879c05a0ab182860c6c302c⟩,
  ⟨1863213, 0x1192046ca00705083ac09202b1a08a8440f02c⟩,
  ⟨1864759, 0x1808420206d01685a458a30509481a464302c⟩,
  ⟨1864763, 0x808c18206d01685a458a30509481a464302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part017Safe : Family 1 12 odd12Part017 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part018 : List Profile := [
  ⟨1864877, 0x28d9414204d0f380b410e0e90c485a460302c⟩,
  ⟨1865261, 0x118d9490200705081241d6189132898c2cb02c⟩,
  ⟨1865357, 0x4080146ca48102680b41d20270c48c0448302c⟩,
  ⟨1865381, 0x2810c6ca481016822c04a189143898c3c702c⟩,
  ⟨1868727, 0x211f18014256345013889c1961230e0c0b204101e⟩,
  ⟨1870651, 0x8f8c2560231a2889c1960e5085872440302c⟩,
  ⟨1870707, 0x10800c2561a91a2889c05610b0e480a440302c⟩,
  ⟨1876917, 0x1b2822c90204d004809421602d143861428f02c⟩,
  ⟨1877783, 0x108d9401202d08582ac1962a514386140cf02c⟩,
  ⟨1877831, 0x81846ca02d0858a9444e0290d3861440302c⟩,
  ⟨1878387, 0x8d941121011138d1405a02b093831c34b02c⟩,
  ⟨1879131, 0x11920418200d02384ac05a02b162869454702c⟩,
  ⟨1879319, 0x81849420ad1b28e0c54a0670c2870c24f008⟩,
  ⟨1879367, 0x108d9401a48101681947060c7033881c30b02c⟩,
  ⟨1882167, 0x818425610124080b40562c30938b842cf02c⟩,
  ⟨1882171, 0x808c25648106080b40562c30938b842cf02c⟩,
  ⟨1882222, 0x2080349023651f1850418e2070518b0434b02c⟩,
  ⟨1882230, 0x2193046ca089056850418e06b1c1881c603000⟩,
  ⟨1882482, 0x173811c982365044818c68a3830a38414387000⟩,
  ⟨1884635, 0x95803490202302683047420eb18286841cb02c⟩,
  ⟨1884903, 0x81840da1690d48e8468a06513280a42c302c⟩,
  ⟨1886555, 0x822418212b075889c68a02b0e4838c70302c⟩,
  ⟨1886823, 0x81840da1a90b48d142822650518e8434b02c⟩,
  ⟨1886830, 0x24080340da04904482841d62650a4858474302c⟩,
  ⟨1887515, 0x11830400e0eb095811c44e383152839474302c⟩,
  ⟨1888439, 0x192840da04304581ac60a1210b38b0c3cb02c⟩,
  ⟨1888730, 0x2708e94116481026830448e1470f287041cb000⟩,
  ⟨1889437, 0x3808c90212b026830c1d60271828e8440b02c⟩,
  ⟨1890359, 0x84047c606d043818c2d23451608e0415302c⟩,
  ⟨1890363, 0x180841c206d07585a468a02b160872470302c⟩,
  ⟨1890414, 0x681b49020a102485041123050758e0415302c⟩,
  ⟨1890422, 0x2708b9c08e08903184042d2345182872434b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part018Safe : Family 1 12 odd12Part018 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part019 : List Profile := [
  ⟨1890650, 0x27081145ce481060822428e1c30748b8c34b000⟩,
  ⟨1891351, 0x3010928425606b015891c5862e1093c0b2015008⟩,
  ⟨1891355, 0x808c18248107581b439230516181a450702c⟩,
  ⟨1891357, 0x11801c9020a1095811c1d602b1508b8c70302c⟩,
  ⟨1892589, 0x1b2820401a0eb02482ac60a1e70a0828c6c302c⟩,
  ⟨1892723, 0x181b411234503280b40922270908e8470702c⟩,
  ⟨1893093, 0x5680146ca043045831c1561e713285846c3028⟩,
  ⟨1894029, 0x4080146ca0ab02680b404e2a5143860c54702c⟩,
  ⟨1894455, 0x30802408612103680b468a3050b48b146c302c⟩,
  ⟨1894459, 0x1080241c206d016818c68a1691828b146c302c⟩,
  ⟨1894491, 0x1092040c600907084ac05a3051628d0424f02c⟩,
  ⟨1894503, 0x21920401a06d044850405a0c7182869474302c⟩,
  ⟨1894507, 0x24080346ca08901281240ca02d0a08c146c302c⟩,
  ⟨1894509, 0x692046ca089024850404a1050168c146c302c⟩,
  ⟨1894510, 0x21803410648103683ac60a1610638b146c302c⟩,
  ⟨1894515, 0x44920420200903680b40c60491828b8c6c302c⟩,
  ⟨1894518, 0x270822415a101031812468a3050558724703000⟩,
  ⟨1894739, 0x920411206d01681940ce02b0638e8468302c⟩,
  ⟨1895447, 0x103084ac05a0ab0158a9458a2431b0c0b2015008⟩,
  ⟨1895451, 0x11830490200902384ac05a02b1628d0454702c⟩,
  ⟨1895453, 0x11828401204724084ac05602d1628d0454702c⟩,
  ⟨1895699, 0x1080249023e30368b9c1960670c28724447008⟩,
  ⟨1901495, 0x48100587a44ce04d042842c0c60a50f0c0b2045020⟩,
  ⟨1902311, 0x6124087a401604d133842c4821410d0c0b2045020⟩,
  ⟨1902391, 0x2121192840161010658594442125034c0b2045020⟩,
  ⟨1902395, 0x2121192840160cb085819c4021870b1c0b2045020⟩,
  ⟨1902439, 0x2121192840160cb033842c2c60a7100c0b2045020⟩,
  ⟨1902446, 0x41211928401a0cb033842c4020e50b1c0b2045020⟩,
  ⟨1903419, 0x10908c0162670158b9404a10b0e4819c44302c⟩,
  ⟨1903511, 0x1808404e1e913380ac5ca3c305282a43c302c⟩,
  ⟨1903515, 0x1808c3d2267013811c0562e51e1872444302c⟩,
  ⟨1903517, 0x282043d2047133809c0562e51e182a444302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part019Safe : Family 1 12 odd12Part019 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part020 : List Profile := [
  ⟨1903853, 0x211928400a04d0458284056281054881c3c702c⟩,
  ⟨1903931, 0x10908c94200b06080ac0ce2450e4888c24f02c⟩,
  ⟨1904029, 0x292841161e902682840563c30548a043c302c⟩,
  ⟨1904057, 0x250808c0161e902683040563c30e4888c3c302c⟩,
  ⟨1904077, 0x250820401a1e902680ac7861050718a0415302c⟩,
  ⟨1904183, 0x908c0c22670808b940562410548a8424f02c⟩,
  ⟨1904187, 0x211800c04626702380ac5ca1c9120842c54302c⟩,
  ⟨1904285, 0x2820408e1e913380ac5ca0271e182a448302c⟩,
  ⟨1904348, 0x423173811c4ce2e5061829420a1c9150c002009022⟩,
  ⟨1905335, 0x124087a4116167051818c4061e5014c0b2051022⟩,
  ⟨1906231, 0x423250810c0c200b0148494482165034c0b2045020⟩,
  ⟨1906235, 0x10908c942003074842c2ce0290c3898424b02c⟩,
  ⟨1906294, 0x4c1211810c0c216b0a4891c24a1650c4c002045014⟩,
  ⟨1906333, 0x40920400e04d0f483a44ce0e112386244c302c⟩,
  ⟨1906343, 0x6124087a401604d051859c14a0690b2c0b2051022⟩,
  ⟨1906357, 0x481005813410a1e9080830c2ce1650f2c0b2051022⟩,
  ⟨1906406, 0x4e10b581349020c9085851448e1a10c3c002009022⟩,
  ⟨1906871, 0x250802c3d208b02680ac20206b012859c3cb02c⟩,
  ⟨1907255, 0x908c94216b015821404a10b014859c5c3014⟩,
  ⟨1907259, 0x270800c2d608502380ac1c22e51e1859c5c3014⟩,
  ⟨1907351, 0x180849021e913380ac2160a510182a448b02c⟩,
  ⟨1907355, 0x180843d2267074809c5ca1450e48f0c24702c⟩,
  ⟨1907357, 0x211801410204713380ac5ca027123879424b02c⟩,
  ⟨1907767, 0x180848464a108080ac5c228112282a424f02c⟩,
  ⟨1907771, 0x10908c94200307080ac5c22810b3839c24f02c⟩,
  ⟨1907869, 0x211928400e08b02683840560c91238a0424f02c⟩,
  ⟨1907879, 0x2928409a02b04587a404a027035859c3cb02c⟩,
  ⟨1907885, 0x250820409a00701587a478602705285942cf02c⟩,
  ⟨1907893, 0x211928411600b026840405602505487943c702c⟩,
  ⟨1907897, 0x250802c09a0c10f4821c0563c30e485142cb02c⟩,
  ⟨1907932, 0x260908c5ce04d045830c1d21450828724583000⟩,
  ⟨1907948, 0x26085ac09a0a104587a41d23c30a28724307000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part020Safe : Family 1 12 odd12Part020 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part021 : List Profile := [
  ⟨1909685, 0x1b2813411600b14382ac18602d08084a460702c⟩,
  ⟨1911021, 0x21802c6ca08b24080b434e0250a0869460702c⟩,
  ⟨1911575, 0x18084846287016819c15610b112829c48b02c⟩,
  ⟨1911665, 0x1b2920408e00913382142020cb0d38c0c30b02c⟩,
  ⟨1913501, 0x40802409a02d0f482ac50e0e11628d8c14f02c⟩,
  ⟨1913525, 0x218d940120ab04580b450e0c91b184844c702c⟩,
  ⟨1914935, 0x10802c202365143818c05a2e517084a424f02c⟩,
  ⟨1914939, 0x10802c6ca02d070818c5ca28717084a424f02c⟩,
  ⟨1915037, 0x2813411602d06187a404e0ab1438d8c48f02c⟩,
  ⟨1915053, 0x2908c09a0a1015822c05a0ab0b3879458302c⟩,
  ⟨1915061, 0x21802c11602d01587a404a2e50528d8c2cf02c⟩,
  ⟨1915065, 0x580b418204704587a45ca02b0a28d8c2cf02c⟩,
  ⟨1915100, 0x26081345ce08b06183843d22c514384a4343000⟩,
  ⟨1915116, 0x2193042d608b0f485041d20c71e1872448b000⟩,
  ⟨1915415, 0x81846ca28701682ac216029094829c58302c⟩,
  ⟨1915419, 0x1808c6ca04714380b45ca10b094861c58302c⟩,
  ⟨1915421, 0x4080246ca0472408a1c05a029085829c58302c⟩,
  ⟨1915437, 0x40810c84600b14380b4156029053859c60702c⟩,
  ⟨1915445, 0x21802c6ca287043809405a1211728d8c5c302c⟩,
  ⟨1915449, 0x60802c046365023920450e02d0c3891460702c⟩,
  ⟨1915508, 0x4e10b5811c9022870a4842c30e125123c002009006⟩,
  ⟨1933751, 0x108f8c01612b1a28f0444e0cb05184843c302c⟩,
  ⟨1933787, 0x10800c2561a91c18f0468a065113838c30302c⟩,
  ⟨1934007, 0x10802c90212b012899c7061011e0848c24b02c⟩,
  ⟨1934055, 0x81843d24811c186a40ca3c1052868414f02c⟩,
  ⟨1934135, 0x5810c2563e113382140c62271e1880405302c⟩,
  ⟨1934139, 0x584ac08a0851f0899c1822271e1880405302c⟩,
  ⟨1934183, 0x908c0c22270d48e0c7820a30a1888414f02c⟩,
  ⟨1934190, 0x211818401a0451f0889c35210b0a4858c40302c⟩,
  ⟨1934195, 0x84ac7c20850d4832c44e3c3080880430f02c⟩,
  ⟨1934231, 0x809c2563e1042899c78606311380a43c302c⟩,
  ⟨1934235, 0x184ac0463e1026899c04e3c3113870424702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part021Safe : Family 1 12 odd12Part021 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part022 : List Profile := [
  ⟨1934237, 0x281342560851f0899c04e3c3113830c3c302c⟩,
  ⟨1934247, 0x30802c7c604324087a47820a701487842c702c⟩,
  ⟨1934259, 0x584ac09a3e1042899c2023c3031889c3c302c⟩,
  ⟨1934261, 0x581342563e1042899c1863c311384043c302c⟩,
  ⟨1934262, 0xb5810c7c648104587a41963c10528704247000⟩,
  ⟨1934749, 0x28f8c10212b022809c44e3c1152839c3c302c⟩,
  ⟨1934791, 0x30803409a4810d48f843d20a503281a434302c⟩,
  ⟨1934795, 0x210038f843520cb032889c54a0e3034c0b2055014⟩,
  ⟨1934797, 0x50811400e4810f486a41163831e082943c302c⟩,
  ⟨1934798, 0x21182b47c60a1026822c14a3c11138394383000⟩,
  ⟨1935005, 0x1f1801c09a48101184ac04e0c31e088143c702c⟩,
  ⟨1935047, 0x3087a490204d1f0803435210b0a1860448302c⟩,
  ⟨1935054, 0x5681341424810f48f843520a50458684313000⟩,
  ⟨1935068, 0x2682b49023e109586a41c20c90458624343000⟩,
  ⟨1935127, 0x908c10a3e1085818c44e267014898440302c⟩,
  ⟨1935131, 0x83042560851f0899c44e2011e1839405302c⟩,
  ⟨1935133, 0x211801c046045050889c4ce3831e0898440302c⟩,
  ⟨1935175, 0x1030908c44e383032850c782261053c0b205100e⟩,
  ⟨1935182, 0x27082b41420450418f8444e0e71e1898440b000⟩,
  ⟨1935675, 0x211802c7c6023022889c04a1031228f0444702c⟩,
  ⟨1935927, 0x10802c256481080899c0c63e1122849424f02c⟩,
  ⟨1935931, 0x10802c256481133818c7c20e1092891424f02c⟩,
  ⟨1936151, 0x301084ac05610b1138d14052201054c0b2051016⟩,
  ⟨1936155, 0x808c18212b133889c1ca3831e1872440302c⟩,
  ⟨1936157, 0x27082b4046047050889c1ca3451c18f04387000⟩,
  ⟨1936171, 0x211802c0460451338f8419622708588042c702c⟩,
  ⟨1936179, 0x10802c256267080818c44e3831e1880439302c⟩,
  ⟨1936185, 0x5808c182047095899c44e02b1e1872448b02c⟩,
  ⟨1936186, 0xb5908c08e085133818c2023831138f04443000⟩,
  ⟨1936241, 0x6811c2560851f086a444e0cb0828f0c24302c⟩,
  ⟨1936663, 0x1808415a423250819c70628105488140d3008⟩,
  ⟨1936667, 0x808c8463e3060889c48a1c914088140d302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part022Safe : Family 1 12 odd12Part022 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part023 : List Profile := [
  ⟨1936669, 0x118f8c00e0a102384ac44e2a5072891478302c⟩,
  ⟨1936717, 0x40908c08a00d0d4841444e0e31c18f0438702c⟩,
  ⟨1936919, 0x180848464a101480ac2162a1054890440b02c⟩,
  ⟨1936923, 0x1808c08e12b240899c0562a1085872448b02c⟩,
  ⟨1936925, 0x11811c00e0a109592047c2267150891431302c⟩,
  ⟨1936988, 0x568f8c18204724084ac112149092861c783000⟩,
  ⟨1937591, 0x1f1802c3d2481045813404a0a309087942cf02c⟩,
  ⟨1938589, 0x382047c604d24087a404e3c1102829424702c⟩,
  ⟨1938638, 0x5082b409a1e90d492041161450748f04303000⟩,
  ⟨1938652, 0x5681349021a909583841160c90748f04303000⟩,
  ⟨1939511, 0x1084ac0163e308092040c62e109382a448b02c⟩,
  ⟨1939515, 0x84ac7c6087070818c5ca345160872424f02c⟩,
  ⟨1940503, 0x301084ac7c648115082a440a245034c0b2015008⟩,
  ⟨1940507, 0x1083842560071f1818c5ca2471528a8424f02c⟩,
  ⟨1940509, 0x11801c14212b0238f8c9021891238b8458702c⟩,
  ⟨1940572, 0x4193048460c1056811c3121c91408e0c5c3000⟩,
  ⟨1941741, 0x56810c00a1e905582247063450638f042c3028⟩,
  ⟨1941815, 0x1080246ca10105580b4196345143861460702c⟩,
  ⟨1941863, 0x108d940160ab0a08194706345016831c60702c⟩,
  ⟨1941875, 0x10802420202509580b444e3831a28f0430b02c⟩,
  ⟨1941941, 0x21822c01612b016809470612111384a478302c⟩,
  ⟨1942173, 0x40802409a0ab0f480b41c22871628d8c14f02c⟩,
  ⟨1942197, 0x21802411612b05580b419238316284846c702c⟩,
  ⟨1942236, 0x2682b4982423070822c1862c51438684607000⟩,
  ⟨1942245, 0x56810c00a1e9044831c1563831a28f042c3028⟩,
  ⟨1942295, 0x1080242560ab016842c1963e10c28d140cf02c⟩,
  ⟨1942325, 0x21802410a02509592044ce383090889460702c⟩,
  ⟨1942343, 0x81846ca02d085889c0521a71a2861440302c⟩,
  ⟨1942355, 0x10803490212b016832c2163e10c2819c40302c⟩,
  ⟨1942373, 0x21908c01a089012889c05a3830a08f0444302c⟩,
  ⟨1942385, 0xb04280942561011138e0c2521871e0c0b2005028⟩,
  ⟨1942421, 0x2813411612b01380b41563e10648d8c24702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part023Safe : Family 1 12 odd12Part023 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part024 : List Profile := [
  ⟨1942437, 0x2810c1164810f4832c05a2870c28f043c302c⟩,
  ⟨1942449, 0x5813411612b080830c7c202d1138d8c3c302c⟩,
  ⟨1942452, 0x270813415a08b05583247c21031e1829430b000⟩,
  ⟨1943607, 0x30810c25600909080b468a0ab1c18b1460702c⟩,
  ⟨1943611, 0x11802418212b02380b45ca02b1a28b1460702c⟩,
  ⟨1943661, 0x2180346ca481044850404a02d0d38c0c34b02c⟩,
  ⟨1943831, 0x818415a4231f1819c5ca18511182a424f008⟩,
  ⟨1943859, 0x10802c20236503180b444e345143891424f02c⟩,
  ⟨1943921, 0x6811c1121011b2889c05a0c70158d8c34b02c⟩,
  ⟨1945655, 0x30810c01612b09082ac05a3231808f0425302c⟩,
  ⟨1945659, 0x10802c25602d070818c9020e91818c842cf02c⟩,
  ⟨1945710, 0x21930415a3650a0831c11206b0748c0c643000⟩,
  ⟨1945718, 0x270810c15a0ab044850418e06b1818f84643000⟩,
  ⟨1945757, 0x2813405a08b055830c3d20270948a1c78302c⟩,
  ⟨1945773, 0x27080141020ad02682ac1463631438c0458b00c⟩,
  ⟨1945781, 0x21801411602d06182ac3d22871b18b0c2cf02c⟩,
  ⟨1945785, 0x5813405a0c1240822c2561210748c0c2cf02c⟩,
  ⟨1945820, 0x5681341821a9240822c3d21810748f0428b000⟩,
  ⟨1945836, 0x56828409a4810f486a41161810748514783000⟩,
  ⟨1947671, 0x103084ac05a0ab0158b14252321181c0b2015008⟩,
  ⟨1947675, 0x808c18212b0168b940562c50948b8424f02c⟩,
  ⟨1947677, 0x11802414204709580b40562e51628d8c5c302c⟩,
  ⟨1947687, 0x61021802c6ca0ab01580b468a303122c0b2015014⟩,
  ⟨1947691, 0x101192842d602501581ac5c22451e0c0aa011014⟩,
  ⟨1947693, 0x21808c84600b25082b404a02b1908c0c153014⟩,
  ⟨1947694, 0x4e1021820415a0ab14381ac6422c5181c00201500c⟩,
  ⟨1947699, 0x10800c20212b0168b940562e10948b1424f02c⟩,
  ⟨1947701, 0x21802c256121043809490202d1918b8478302c⟩,
  ⟨1947702, 0x260840408e063173821c6ca2870358c04587000⟩,
  ⟨1947705, 0x11830401604709580b45ca02b1a28c0c2cf02c⟩,
  ⟨1947706, 0x270811c2d6063080821c5ca06b1438c04783000⟩,
  ⟨1947740, 0x270803408e0e105682249020c70e48e0c60700c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part024Safe : Family 1 12 odd12Part024 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part025 : List Profile := [
  ⟨1947756, 0x270810c15a0c7044838c2c22e51e18c047c3000⟩,
  ⟨1947764, 0x270811c18e0890a0920415a0a31c18c04783000⟩,
  ⟨2209975, 0x30810c05a00b0f482ac0561290528f0464302c⟩,
  ⟨2218551, 0x818420206d13385a458e02b1d0891424b02c⟩,
  ⟨2284087, 0x1810c64a06d0b48b1c056085014859c5c302c⟩,
  ⟨2284635, 0x808c1823a307581b40562c71428b841cf02c⟩,
  ⟨2305339, 0x106082345ca12901588940ce1650b1c0b2055028⟩,
  ⟨2311991, 0x1810c0da08d1d1899c58e265090888438f02c⟩,
  ⟨2311995, 0x2108a9c11a0eb1d1811400e025084819c4c302c⟩,
  ⟨2313783, 0x181b42022670428e8c58e04913281a448b02c⟩,
  ⟨2313787, 0x1083ac8420c1036801c2d20690148b8c54302c⟩,
  ⟨2315111, 0x30802c08606d1c2899c282265035859c50b02c⟩,
  ⟨2316855, 0x81840da1011338e8c58e02b142891424b02c⟩,
  ⟨2316859, 0x10830401606d0758e8c0d60291328a1430f02c⟩,
  ⟨2319671, 0x1810c54e02d0b4900411a121163890c2cb02c⟩,
  ⟨2319675, 0x36802405a0c102285a411a401163819c68302c⟩,
  ⟨2319723, 0x36802c04602d0228e148020c70848d8c48702c⟩,
  ⟨2321463, 0x818405a10103680ac2d22c71718a8c48b02c⟩,
  ⟨2321467, 0x808c05a0c10368e8c0562c71418a8c48b02c⟩,
  ⟨2322791, 0x81840da02d0a08e8c58e0650d38d8460302c⟩,
  ⟨2322795, 0x81b405a385046819418e401163850460302c⟩,
  ⟨2322797, 0xb025821c1561412008d8c18e0a3190c0aa059028⟩,
  ⟨2322798, 0xb581b41d604b2108e8c28208d063840c683000⟩,
  ⟨2327479, 0x210802c0c20430958e144ce3c1090878424b02c⟩,
  ⟨2329495, 0x908404e12b133823444e06301482a43c302c⟩,
  ⟨2333239, 0x1084ac4ce00b08090840c62e50b3849c24b02c⟩,
  ⟨2335159, 0x1084ac70a4210168024212025090889460702c⟩,
  ⟨2335195, 0x10800c70a02d0f48d8c2121a7071889424702c⟩,
  ⟨2336110, 0x568a9c352421022831c11a2270a5840c40b000⟩,
  ⟨2339035, 0x808c70a02d095809c0c61290748f0460302c⟩,
  ⟨2339175, 0x61021802c1561410358c8c2ce285180c0aa059028⟩,
  ⟨2339179, 0x11c2831c0ca08d03585041d2301112c0aa059028⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part025Safe : Family 1 12 odd12Part025 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part026 : List Profile := [
  ⟨2339181, 0xb0258e1410e0251b184242823e10b1c0aa059028⟩,
  ⟨2339182, 0x16b1928e14096421063838c2121670b0c002055004⟩,
  ⟨2339275, 0x808c70a02d0f4831c2123e11b187841cb02c⟩,
  ⟨2339931, 0x83042560890168e1429612907481a460302c⟩,
  ⟨2339950, 0x568a9c0963250a0822418e0ab152828c803000⟩,
  ⟨2339958, 0x568a9c09608919282ac18e1410518a94803000⟩,
  ⟨2340142, 0x22828454e2290438c948420ab0a3858c44b000⟩,
  ⟨2403783, 0x1080146ca2a50168e0c18e22701381a43c302c⟩,
  ⟨2418455, 0x8f8c15a12b055818c10a2c70a58d04547008⟩,
  ⟨2419991, 0x8f8c15a12b03182ac58e08d03382a4683008⟩,
  ⟨2439351, 0x80b43d22e504584040561290128b143cb02c⟩,
  ⟨2443063, 0x81b44ce3850468b1c296265031828c44302c⟩,
  ⟨2443067, 0x81b411a0eb0608e1458e2650a5861c2c702c⟩,
  ⟨2444855, 0x81840da267163852c2d226505189140d302c⟩,
  ⟨2444859, 0x1083ac18206d0038b1c2d226517181a405302c⟩,
  ⟨2450743, 0x910c0c206d0b484a414634103388940d302c⟩,
  ⟨2451223, 0x30108d9415602d1b186140ce341110c0b2011022⟩,
  ⟨2451253, 0x218d9401608d01280b42d212113284a468302c⟩,
  ⟨2452247, 0x1808488636517382ac2520290c2888c24b008⟩,
  ⟨2452535, 0x30810c05a00903680ac5ca14b1638a0c54702c⟩,
  ⟨2452539, 0x808c05a0c103680ac2d22c7171891454702c⟩,
  ⟨2452759, 0x1808405a36517380ac1562c7033888c48b008⟩,
  ⟨2453015, 0x180846ca2e713382ac0562c7014890424b008⟩,
  ⟨2453019, 0x83046ca02301580b458e2e5141849c48702c⟩,
  ⟨2453021, 0x408d9408e00907080ac58e02d1728a0c54702c⟩,
  ⟨2453037, 0x118d9414200b02480ac05a0ab1b1890c68302c⟩,
  ⟨2453045, 0x218d94016085015899c04a1290b480a454702c⟩,
  ⟨2453049, 0x1b2830404600b02380b42d2363132861c48b02c⟩,
  ⟨2458551, 0x5810c15a12b133889c7823830428094243024⟩,
  ⟨2460567, 0x809c15a1e91338b947c2085031829424f024⟩,
  ⟨2466231, 0x2184ac1160090168e0c6c6227012848444b02c⟩,
  ⟨2466711, 0x10800c2560270168d8c7c2227014829c3c302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part026Safe : Family 1 12 odd12Part026 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part027 : List Profile := [
  ⟨2466741, 0x218d9401608b0558d8c05a383064848444302c⟩,
  ⟨2467607, 0x8d9415a0ab042899c0c63831b189840cf008⟩,
  ⟨2467655, 0x8d9405a0c715282240ca2271c1850c0d302c⟩,
  ⟨2468023, 0x1810c25608b01682ac2521211c18b1460702c⟩,
  ⟨2468247, 0x8d9411602d01382ac706363052832424702c⟩,
  ⟨2468275, 0x10800c05a1e917284a404e3e1090888c24f02c⟩,
  ⟨2469143, 0x18f8c15a12b0238b9454a08d0c2819c153008⟩,
  ⟨2474807, 0x81b44ce2c70318e142020851d0899444302c⟩,
  ⟨2474855, 0x81840da2670b48b1c7c20650a08e0438b02c⟩,
  ⟨2474867, 0x81b44ce0631c28b1c10a1011d0899444302c⟩,
  ⟨2474934, 0x56899c09208d1c28b1c7c21e90618404383000⟩,
  ⟨2475799, 0x82b47c612b16382140c62270148e8440b008⟩,
  ⟨2475830, 0x2182b48862c70468e142560c50a5861c38b000⟩,
  ⟨2476599, 0x81b458e10113382142d2063132891474302c⟩,
  ⟨2476823, 0x1808415a2c7036899c44e02b0148e84387008⟩,
  ⟨2476950, 0x2080148860ad163830c70a1e90548a0c40f008⟩,
  ⟨2477335, 0x82b47c606d0318b9454a08d03382a4503008⟩,
  ⟨2477339, 0x83041d606d113823454a02b0a58a041cf02c⟩,
  ⟨2477341, 0x40801c08e12b075838444e2c70158b8c70302c⟩,
  ⟨2477591, 0x182b42560850238b1c4ce2e50a589940d3008⟩,
  ⟨2477622, 0x56840410a06d031812458e2671c28994783000⟩,
  ⟨2501863, 0x918454e08b01680940560a5162819454702c⟩,
  ⟨2501869, 0x230801454e08b025828405a1a7162860c40f02c⟩,
  ⟨2502087, 0x2808454e44105580b418e10903488943c702c⟩,
  ⟨2508599, 0x1910c8c22a702182140d2343033898440302c⟩,
  ⟨2508603, 0x8a9c11a0eb1d18b1c4ca02508484842c702c⟩,
  ⟨2510391, 0x910c8c22a708082140c62a11208b8c24f02c⟩,
  ⟨2510395, 0x183ac54e4411d182141c20490348a842cb02c⟩,
  ⟨2512439, 0x8c940da087080818c2d22c71328d0c38f02c⟩,
  ⟨2512443, 0x10800c1d606d07085a458e2650348d0c1cf02c⟩,
  ⟨2513463, 0x180840da32508085a44c6167035899414f02c⟩,
  ⟨2513467, 0x180848c20eb03683840562631718a1424b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part027Safe : Family 1 12 odd12Part027 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part028 : List Profile := [
  ⟨2513526, 0x2218b9c8c206d024818c10e1490518d0c583000⟩,
  ⟨2513975, 0x18a9c8c20870808c9405604915082a42cb02c⟩,
  ⟨2513979, 0x10800c54e0eb0708e8c05606b1508a142cb02c⟩,
  ⟨2516279, 0x1810c54e44101682342d212112188942cb02c⟩,
  ⟨2518071, 0x3080240862a701680ac58e14b0558a8c50702c⟩,
  ⟨2518075, 0x808c18244101681b474628112181a468302c⟩,
  ⟨2520119, 0x180842022a701685a44122c509481a460302c⟩,
  ⟨2520123, 0x10800c54e0e10b480b41d22c503484a460302c⟩,
  ⟨2524087, 0x91847c612b056823404e025014829c24b020⟩,
  ⟨2526067, 0x188a435212b220823444e047081848434b020⟩,
  ⟨2526103, 0x184ac04e0ad220889c08e08d05480a414f028⟩,
  ⟨2526663, 0x818454e1a911380ac54a0a503282a440f02c⟩,
  ⟨2526838, 0x230910c5ce12b02582240c614b082871c40b000⟩,
  ⟨2526919, 0x30918400a3e3153812c04e0a9103829c48302c⟩,
  ⟨2531767, 0x84ac11a02d1138e0c04a129084889424302c⟩,
  ⟨2532807, 0x280846ca0c701682ac7062a501381a43c702c⟩,
  ⟨2540343, 0x8f8c0da2c71d1818c10a1091c088840cf02c⟩,
  ⟨2540391, 0x81840da1a922085a40ca3431c085840cf02c⟩,
  ⟨2540403, 0x186a42563a3220821421204b1c0848440302c⟩,
  ⟨2540470, 0x22182b40da08d1d181241862c70a4842438b000⟩,
  ⟨2541335, 0x8f8c8c206315382142122611d088040cf02c⟩,
  ⟨2541366, 0x21910c15a08d0318b1c74612b0a3871c40b000⟩,
  ⟨2542135, 0x182b404206d16384042d22650538e04153028⟩,
  ⟨2542183, 0x81840da1a90b49104282065171871470302c⟩,
  ⟨2542195, 0x1808435206d22085a40ca2e3090849470302c⟩,
  ⟨2542198, 0x56910c8c212b044812c0c61490518d0c40f000⟩,
  ⟨2542294, 0x221918415a12b025830c11614908382a440f000⟩,
  ⟨2543127, 0x1808415a4611f181b42960a71308494703008⟩,
  ⟨2543158, 0x56910c2022a703182147460491528a8440f000⟩,
  ⟨2548023, 0x18d9405a08d02482ac252383033842430b02c⟩,
  ⟨2548071, 0x81b488202d0a082240ca0c71138d8468702c⟩,
  ⟨2548083, 0x181b411a02d024889c0ca383163848468702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part028Safe : Family 1 12 odd12Part028 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part029 : List Profile := [
  ⟨2548150, 0x22182b46ca04904691841861470838704683000⟩,
  ⟨2549015, 0x1808425602d05591042121850a5890c6c302c⟩,
  ⟨2549046, 0x22182b40924610468d9418a1030c2851c683000⟩,
  ⟨2549158, 0x2218124452461153823418a1030a58614487000⟩,
  ⟨2556855, 0x230802c3d204304690044ce06301487842c702c⟩,
  ⟨2557671, 0x10918400a1e9133900404e025034890438f02c⟩,
  ⟨2557751, 0x230802c0c2043153899c80206703488042c702c⟩,
  ⟨2557755, 0x918454e08d133900404a0e1072888424b02c⟩,
  ⟨2557799, 0x230802c54e08d025899c802025051850444302c⟩,
  ⟨2557806, 0x22191842d62a7025823418a14b032858c30f000⟩,
  ⟨2558779, 0x210059184802063084888424a029093c0aa059028⟩,
  ⟨2558871, 0x180848c21e9013899c802029093848c38702c⟩,
  ⟨2558875, 0x191843d2267200823404e047014870c24702c⟩,
  ⟨2558877, 0x287a408e42105082344ce2e5054839444302c⟩,
  ⟨2559291, 0x1230823418214b0158a8448a1650b1c0aa059028⟩,
  ⟨2559389, 0x22191843d20070238234296027061888c48b02c⟩,
  ⟨2559417, 0x22191840161e9046811418214b111891438302c⟩,
  ⟨2559543, 0x1091840162671538404802063120849424f02c⟩,
  ⟨2559547, 0x230899c0460c10038a9c08e4011208a840d302c⟩,
  ⟨2559645, 0x173811c00e1e9210822c04e0c3172852c483028⟩,
  ⟨2561591, 0x918454e2670438404802063142849440702c⟩,
  ⟨2561595, 0x91844ce2a704383840c6401142849440702c⟩,
  ⟨2561654, 0xb5910c8c204b153821c18a14b0518a1430f000⟩,
  ⟨2561831, 0x30810c8c200b153899c0ce40103488042c702c⟩,
  ⟨2561835, 0x918454e267043819c04a40108181a44c302c⟩,
  ⟨2561837, 0x230808c08a16b0038a9c1422672008a14403018⟩,
  ⟨2561838, 0x23085ac88604515382840ce08d0b385942c7000⟩,
  ⟨2562615, 0x2100584040c62e50b381ac50a209170c0aa059028⟩,
  ⟨2562619, 0x1060808c5ca06b0b3861c50a2c1074c0aa059028⟩,
  ⟨2562715, 0x10800c3d22670708b9480206b091880c3cb02c⟩,
  ⟨2562859, 0xb022823404a2e520084240d6067110c0aa059028⟩,
  ⟨2562955, 0x101183245ca40103584241ca1e10f2c0b2055028⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part029Safe : Family 1 12 odd12Part029 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part030 : List Profile := [
  ⟨2563127, 0x18a9c8c21010438c9408e02b1708a0415302c⟩,
  ⟨2563131, 0x10918454e00719283840c61671708a041d302c⟩,
  ⟨2563257, 0x230802c1160c10f48c9408e4010a2839c24702c⟩,
  ⟨2563371, 0x808c8c22a719280942121670158a842c702c⟩,
  ⟨2563467, 0x10918400e2a719284241924010a283943c302c⟩,
  ⟨2563491, 0x1091840162a719280ac2120c90a2859c38302c⟩,
  ⟨2563497, 0x22918488616b15382341921030a2859c2cb000⟩,
  ⟨2564535, 0x1810c3d2385016822c802363052878430b02c⟩,
  ⟨2565431, 0x910c54e0ab046818c212129033858c44b02c⟩,
  ⟨2565479, 0x308a9c01646102180b42961a70b281a448702c⟩,
  ⟨2566327, 0x2187a411602d0058b9414a4010128d8c24702c⟩,
  ⟨2566551, 0x8d9405a2e5045809c8420a5064848c24f02c⟩,
  ⟨2566579, 0x10800c3d202d1729004242027094888c24f02c⟩,
  ⟨2567223, 0x30810c6ca00901690842422e5140859454702c⟩,
  ⟨2567227, 0x808c6ca46101683040562810b2891454702c⟩,
  ⟨2567447, 0x1808454e02d08482ac29602b1408d8c48702c⟩,
  ⟨2567475, 0x18d948c202d080811c11a02b111891454302c⟩,
  ⟨2569271, 0x10802c6ca1010168e140c62090948a1460302c⟩,
  ⟨2569275, 0x108d9401602d0708e140c60e90948a1460302c⟩,
  ⟨2569326, 0xb5910c8c22a7025821c18e14b05181a42cb000⟩,
  ⟨2569334, 0xb5910c54e461025821c18e14b05185940d3000⟩,
  ⟨2569511, 0x8d9410e385016908404a067084861450b02c⟩,
  ⟨2570295, 0x108d94016101016818c5ca1291048b8450b02c⟩,
  ⟨2570299, 0x1b2808c01602d060811c5ca02b0948b8450b02c⟩,
  ⟨2570395, 0x8d9405a0c10458b9428a02b0948b0424f02c⟩,
  ⟨2570419, 0x180b420208b02387a45ca02b16284a43cb02c⟩,
  ⟨2570425, 0x580b408e08b0f48b941c20c320084a43cb02c⟩,
  ⟨2570659, 0x108d940162e501680ac1921450848d8c3c302c⟩,
  ⟨2573111, 0x81b411a2671c2818c58e101200888424b02c⟩,
  ⟨2573115, 0x181b411a0eb0248e1458e2650818d0c24302c⟩,
  ⟨2573159, 0x10468e1404a2c703285044ca3430b1c0b2055028⟩,
  ⟨2573166, 0xb581b411a46105083ac0964010a4858c30f000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part030Safe : Family 1 12 odd12Part030 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part031 : List Profile := [
  ⟨2573171, 0x182340da2671c2812c8022c7081848444302c⟩,
  ⟨2573238, 0xb581b411a0491d1899c882149064840c247000⟩,
  ⟨2573623, 0x115382340c6169163819c8020a30b2c0b2051012⟩,
  ⟨2573627, 0x83ac54e08d0b4900458e063033840c2cb02c⟩,
  ⟨2573879, 0x1810c0da2670428e1458e14b13281a448302c⟩,
  ⟨2573883, 0x181b41d6049042838458e385034899468702c⟩,
  ⟨2574103, 0x180840da4431d18b1c212069033888438f02c⟩,
  ⟨2574107, 0x1081b41820eb003908470a069130819c68702c⟩,
  ⟨2574109, 0x22918411a0070508a9c4ce14b13288044c302c⟩,
  ⟨2574119, 0x30802c08606d230899c296069132888438f02c⟩,
  ⟨2574123, 0x46918454e0eb00380940921090a589941cb02c⟩,
  ⟨2574125, 0x21823454e0eb003809429626516385a414f02c⟩,
  ⟨2574126, 0xb582348c22a7075812418a14b132840c30f000⟩,
  ⟨2574131, 0x82340da2671d184040c62c7132888438f02c⟩,
  ⟨2574133, 0x5810c11a2a70128e8c842267090888424b02c⟩,
  ⟨2574134, 0x2185ac8862a7046918418a14b120861c38b000⟩,
  ⟨2574137, 0xb5823454e0eb02483148823a3090842438b000⟩,
  ⟨2574138, 0xb582348c22a7075812418a14b132840c30f000⟩,
  ⟨2574903, 0x81845ce06d0808b1c2d226512282a414f028⟩,
  ⟨2574907, 0x8b9c0da085070818c7462c71328914507028⟩,
  ⟨2575415, 0x910c0c2461036828c2962a112281a450702c⟩,
  ⟨2575419, 0x808c1d60c103690842d22a10348b8c1cf02c⟩,
  ⟨2575895, 0x8b9c88606d23082140c60291208a845c7008⟩,
  ⟨2575899, 0x830404606d07590845ca0691308b8c24b02c⟩,
  ⟨2575901, 0x173811c0460a10038a9c7462c7132829c483028⟩,
  ⟨2575911, 0x30810c01606d230899c296265034890438f02c⟩,
  ⟨2575915, 0x808c2d62a713380948423a30348714483008⟩,
  ⟨2575917, 0x1182841d600715381247462c7132881c14f02c⟩,
  ⟨2575918, 0x4085ac0da461024899c2960a3034899448b000⟩,
  ⟨2575923, 0x182142022a7133811c7462c713281a448302c⟩,
  ⟨2575925, 0x218b9c0162a7230821404a14b132890414f028⟩,
  ⟨2575926, 0x173840454e047042899c0c63a31638994483000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part031Safe : Family 1 12 odd12Part031 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part032 : List Profile := [
  ⟨2575929, 0x6085ac1d6461024821454e121132881c687000⟩,
  ⟨2575930, 0xb583ac10a461024840454e0631328d0c40f000⟩,
  ⟨2576014, 0x208b9c0da461133841c1920a5200860c38f000⟩,
  ⟨2576028, 0x173811c88646115383841160c90c18a04153000⟩,
  ⟨2580791, 0x181b405a08d0248e140ce129200842430b02c⟩,
  ⟨2580839, 0x3081b401602d0a0812c0ca1691b1900468302c⟩,
  ⟨2580851, 0x181b411a02d1c281248420650338d0c30b02c⟩,
  ⟨2580918, 0x22181242d636504691841921210818784683000⟩,
  ⟨2581559, 0x30810c01202d03684842d24011638d0454702c⟩,
  ⟨2581563, 0x808c0da0c101685a48022c7034890c68302c⟩,
  ⟨2581783, 0x301080b4156109210852c30a2431b0c0b2055014⟩,
  ⟨2581799, 0x30810c01606d01690842d214b12181a468302c⟩,
  ⟨2581811, 0x181b405a0490468e142421092008b1c48702c⟩,
  ⟨2581813, 0x5812454e08d016848404a461200842448702c⟩,
  ⟨2581814, 0x22185ac092365031840411a461121871c2cb000⟩,
  ⟨2582583, 0x818405a10103680ac2d21291818d0458b02c⟩,
  ⟨2582587, 0x1180b40160c103681240563a30948c0c68302c⟩,
  ⟨2582710, 0x22185ac09208b1b2828c1921211c284a440f000⟩,
  ⟨2583575, 0x818405a06d173918405614b140890c683008⟩,
  ⟨2583579, 0x808c18206d01680ac7462c71418a8c48b02c⟩,
  ⟨2583581, 0x11828408e0090168a9c0562c71d18a0c54702c⟩,
  ⟨2583591, 0x30810c01602d03680ac2961691218d8c68302c⟩,
  ⟨2583595, 0x808c88616b1b2918404a0691218a0c1cf008⟩,
  ⟨2583597, 0x11810c0162a701580b404a3a31b1890c50702c⟩,
  ⟨2583598, 0x40910c2d604903691842960a3034890c683000⟩,
  ⟨2583603, 0x10800c05a10103680ac7462c7141891454702c⟩,
  ⟨2583605, 0x485ac05a1010248a9c8c202b0128a8c5c7004⟩,
  ⟨2583606, 0x30910c2d60490908a9c1463a31218d8c2cb000⟩,
  ⟨2583609, 0x1183042d60490168d948c202b12185946c3000⟩,
  ⟨2583610, 0x221830409200b1738d948c2121121871c2cb004⟩,
  ⟨2668907, 0xd046811444e0cb03581941c61a7112c0b2055028⟩,
  ⟨2677851, 0x1095830411206b18281a41c62e30d2c0b2051026⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part032Safe : Family 1 12 odd12Part032 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part033 : List Profile := [
  ⟨2681179, 0x1081b405a00d113838458e02b0638e8434b02c⟩,
  ⟨2681947, 0x101181b418202b0948b8c1ce281151c0b204d028⟩,
  ⟨2682135, 0x82b405a12b055832c05608d152819c44b008⟩,
  ⟨2682139, 0x81b405a0e111382342520cb015889444702c⟩,
  ⟨2682141, 0x4828408e12b016823444e02b163852c68302c⟩,
  ⟨2682187, 0x81b405a227032831c11a02b163852c68302c⟩,
  ⟨2692839, 0x81843d23851338f0c4120a30b385044c302c⟩,
  ⟨2708327, 0x908c4ce08d0b4850404a265051859c4c702c⟩,
  ⟨2710414, 0x1d2908c08a0a104683ac70a0a9033880c507000⟩,
  ⟨2716007, 0x2181b401a02d0a082342d20cb1828b1c2cf02c⟩,
  ⟨2716011, 0x1080340da02d1c2819418e1411828d8c44b02c⟩,
  ⟨2716013, 0x211810c10200b01682ac2821670d38c0c64302c⟩,
  ⟨2716014, 0x1d2908c1d60a102482ac11a0671128584683000⟩,
  ⟨2716461, 0x211808c0160a102280b42d20e90b38d8460302c⟩,
  ⟨2716487, 0x818405a06d0328e1434e363112819c14f02c⟩,
  ⟨2716517, 0x211810c11a00b01685042d20cb0b3882460302c⟩,
  ⟨2720695, 0x10899c0163e10958e14786101064848c38302c⟩,
  ⟨2724535, 0x10899c00a12b1c28824786027031859c24b02c⟩,
  ⟨2724775, 0x21180840160ad1c2829c1922090518f0414b028⟩,
  ⟨2726455, 0x9581844ce00b080811c7862e5015859c24b02c⟩,
  ⟨2728885, 0x21802c2563e10468e1405a025094829c28f02c⟩,
  ⟨2730299, 0x211802405a0470608f845ca08d111819c1cb02c⟩,
  ⟨2732269, 0x211810c10200b01682ac6461410b38c043cb02c⟩,
  ⟨2732391, 0x211810c01a06105580b42821a70b38c0c58702c⟩,
  ⟨2732395, 0x908c05a385012819411a1a70a08c0444b02c⟩,
  ⟨2732397, 0x211810c01602d055821c1961a70a08c0478302c⟩,
  ⟨2732398, 0x211810c15a1a91c2831c11a0e31f08584603000⟩,
  ⟨2732461, 0x211801408602d04382ac7c20cb0728c043cb02c⟩,
  ⟨2732493, 0x211803408a02d046889c04e0cb123869c1c702c⟩,
  ⟨2732725, 0x21802c05a12b055821c1863e11b180a460302c⟩,
  ⟨2732965, 0x21908c05a16b0468f841920ab0c380a4443000⟩,
  ⟨2734135, 0x818425602d08082ac0562c10948f0464302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part033Safe : Family 1 12 odd12Part033 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part034 : List Profile := [
  ⟨2734139, 0x9580b404600b060811c5ca02b0948f045c302c⟩,
  ⟨2734379, 0x908c04616b012840c5ca02b111859c607028⟩,
  ⟨2736999, 0x1080340da1a906585a47c23c3032850438b02c⟩,
  ⟨2739479, 0x121182b40560cb046852c5421c3102c0a2011026⟩,
  ⟨2739483, 0x83ac0da0e1113823458e0cb0158b8c38702c⟩,
  ⟨2739485, 0x383ac08e12b070889c11a02b163832c5c702c⟩,
  ⟨2740583, 0x680840da1a90a085a41963c30518c142cf02c⟩,
  ⟨2740587, 0x1080340da0eb0b4832c2061411638c1474302c⟩,
  ⟨2740589, 0x211803410204507585a41460e31828e8458702c⟩,
  ⟨2740590, 0x6908c74a0490d4889c1960e30328584783004⟩,
  ⟨2740686, 0x68e9408a423075889c1961070a28f04383004⟩,
  ⟨2741031, 0x30802c0da0ad0248e1414e0a31e18f840cf028⟩,
  ⟨2741158, 0x218e944ce00b036832c10e227035851478300c⟩,
  ⟨2742327, 0x81842020ad03685a40562c717082a4703028⟩,
  ⟨2742331, 0x10800c1d60e103681ac2d202b1718b0470302c⟩,
  ⟨2742823, 0x30810c0da00b13385a478602b01487142cf02c⟩,
  ⟨2743047, 0x81848460ad13380ac44e203014870c743008⟩,
  ⟨2764013, 0x81006812c15602d0d3809c2961890d2c0b2055024⟩,
  ⟨2764091, 0x115382342520c101588940ce1650b1c0b2051026⟩,
  ⟨2764139, 0x2a7006823405a04b012852c0ca1a7072c0b204d024⟩,
  ⟨2764237, 0x4088a400a2a702582ac05a1a70828894313024⟩,
  ⟨2767211, 0x4600d06581141d21030b38b0450b02c81540a204d024⟩,
  ⟨2773863, 0x108c9401a06d1d1832c58e14113281942c702c⟩,
  ⟨2775655, 0x308c940da00d1d18b1c282049051899434b02c⟩,
  ⟨2776119, 0x18a9c64a1010438e8c0d60490158a842cb02c⟩,
  ⟨2776123, 0x10800c54e0eb0708e8c0d602b1508a142cb02c⟩,
  ⟨2776155, 0x808c18206d1d183ac58e305034839c50702c⟩,
  ⟨2776171, 0x153808c64a00d1d18b1c0920250328c142c302c⟩,
  ⟨2776179, 0x1538c9401a1010438e8c58e0490128c142c302c⟩,
  ⟨2778423, 0x4810c0da02d16385a411a305090832c68702c⟩,
  ⟨2778427, 0x181b474604904680b4252305070839468302c⟩,
  ⟨2778475, 0x81b47462c704680b41961a7084850448702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part034Safe : Family 1 12 odd12Part034 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part035 : List Profile := [
  ⟨2780215, 0x30802408602d0368b1c2d202b0a58d0454702c⟩,
  ⟨2780219, 0x808c05a0c10368e8c25202b1408a8c68302c⟩,
  ⟨2780251, 0x1081b474602d0068b1c1c202b0638a8c34b02c⟩,
  ⟨2780267, 0x808c54e3a316380b40ca02b0638a8c2cb02c⟩,
  ⟨2780275, 0x1080b40da3a3080803458e0630d38a8c34b02c⟩,
  ⟨2781543, 0x36810c01a2c7016850411a0cb0b48c142cf02c⟩,
  ⟨2781547, 0x81b405a08d163832c2d214118284242cf02c⟩,
  ⟨2781549, 0x23006811458e0ab182828c18e3610b3c0aa059028⟩,
  ⟨2781550, 0x1d281b41d604b16382341961410b4840c687000⟩,
  ⟨2782263, 0x1810c05a06d16385a410e1211828d0c6c302c⟩,
  ⟨2782267, 0x81b458e3a3016838410e0631828a1464302c⟩,
  ⟨2782299, 0x1808c0da3a316380b40961a703281a464302c⟩,
  ⟨2782315, 0x808c58e2a701685a40ca02518281a468702c⟩,
  ⟨2782323, 0x3680b42022c71d1803410e0490318c146c302c⟩,
  ⟨2818999, 0x211802c086385200899c11a06303387842c702c⟩,
  ⟨2819815, 0x10899c0161e91c29004786025051890428302c⟩,
  ⟨2819895, 0x211802c0864011338e1411a025090888424b02c⟩,
  ⟨2819899, 0x211899c80208d0228e1400e0c103388044c302c⟩,
  ⟨2819943, 0x211802c0864011c282344ce06701288842c302c⟩,
  ⟨2819950, 0x21185ac0964011338e1414208d0a189042c3000⟩,
  ⟨2820923, 0x211802c4ce401046811c1822e5090888424b02c⟩,
  ⟨2821015, 0x87a404e2672008b94786085052818c3c302c⟩,
  ⟨2821019, 0x1808c3d2267200811c5ca0271e1870c24702c⟩,
  ⟨2821021, 0x211801411a26702290045ca027064878438702c⟩,
  ⟨2821435, 0x1211823418214b0158a8448a1650b1c0b2051026⟩,
  ⟨2821533, 0x114808c00e1e902290041422e51e18a043c3028⟩,
  ⟨2821561, 0x114802c11a4210f4811c18214b1c2870c307028⟩,
  ⟨2821687, 0x21180844ce00b08090045ca063120849424f02c⟩,
  ⟨2821691, 0x211899c0460c1003811c8022e51208a840d302c⟩,
  ⟨2821789, 0x23899c0460070f490047862e5013830c48302c⟩,
  ⟨2823015, 0x2118184016385025899c8021410518a1440302c⟩,
  ⟨2823735, 0x908c4ce1011c2821c8020630928a1440702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part035Safe : Family 1 12 odd12Part035 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part036 : List Profile := [
  ⟨2823739, 0x908c4ce0871c283848020630928a1440702c⟩,
  ⟨2823783, 0x211818401604b1338e14146141104859c50b02c⟩,
  ⟨2823795, 0x10908c4ce00b1c290040ca0630928a1428702c⟩,
  ⟨2823798, 0x21185ac0962671c2821c8020c5051850450b000⟩,
  ⟨2823907, 0x899c3d2385043900404e06b01285140d302c⟩,
  ⟨2823975, 0x10908c0162671c2819c80202505181a444302c⟩,
  ⟨2823979, 0x908c4ce385046819c802103012839444302c⟩,
  ⟨2823981, 0x211808c2d6045003899c142385074859c50b018⟩,
  ⟨2823982, 0x21185ac08a0671338e1411a401062840c483000⟩,
  ⟨2824759, 0x21180840162670808b940c6209142859c24b02c⟩,
  ⟨2824763, 0x10908c4ce00b0708b940c62850b383a424b02c⟩,
  ⟨2824859, 0x908c4ce0850708b948020c9091880c3cb02c⟩,
  ⟨2825003, 0x211802c08a08d13380945ca103200819c44302c⟩,
  ⟨2825099, 0x908c11a267172809c19202b123851438302c⟩,
  ⟨2825271, 0x1908c2023250438b9408e02b1708a0415302c⟩,
  ⟨2825275, 0x10908c00e3250708b940c62e1140859c1d302c⟩,
  ⟨2825401, 0x211801c2d60470608c9470a02b0a28b8448f004⟩,
  ⟨2825515, 0x908c0463250128b9421202b0b38a842c702c⟩,
  ⟨2825611, 0x10908c00e325084852c5ca0c9074860c50302c⟩,
  ⟨2825635, 0x10802c64a1e91729004212025035851430702c⟩,
  ⟨2825641, 0x21181142d63250a5821c70a1090648824387000⟩,
  ⟨2828603, 0x211802405a047172900411a0c1033888c1cb02c⟩,
  ⟨2828701, 0x287a405a0470468b9480202706184a444702c⟩,
  ⟨2828729, 0xb587a408e02d046900470a0c109084a4447000⟩,
  ⟨2830695, 0x211803415602d0a0832c09608d0d3819444b02c⟩,
  ⟨2830699, 0x908c70a02d01282340ca1410d3889460302c⟩,
  ⟨2830701, 0x211810c0160811c280b42820e90b38c0450b02c⟩,
  ⟨2830702, 0x21188a464a385025828410e0e320086142c7000⟩,
  ⟨2832439, 0x10908c016101016818c5ca2091428b842cf02c⟩,
  ⟨2832443, 0x211808c01602d060811c5ca02b1428b842cf02c⟩,
  ⟨2832569, 0xb5908c05a0471c2830c2020872008c0450b000⟩,
  ⟨2832683, 0x10908c01602d0128b94056109033859c50b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part036Safe : Family 1 12 odd12Part036 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part037 : List Profile := [
  ⟨2832809, 0x21181142d602d1c282341924010a284243c3000⟩,
  ⟨2835303, 0x30802c0da3851338f0c80214102581942c702c⟩,
  ⟨2835310, 0x2118e941d608d1d1832c092067081868c30f000⟩,
  ⟨2835767, 0x10368e8c11a2c718284841961090b1c0a2059012⟩,
  ⟨2835771, 0x83ac0da08d0b48c1458e0e10318d0c1cf02c⟩,
  ⟨2835819, 0x21183ac01608d0248e1404a305081850468702c⟩,
  ⟨2836263, 0x30802c08606d133908470a14b034888438b02c⟩,
  ⟨2836267, 0x21183ac11a007012812470a14b08489941cb02c⟩,
  ⟨2836269, 0x211802c11a0eb02280942d2265014828c68702c⟩,
  ⟨2836270, 0x21185ac1d608d0a5812470a0c5182840c30f000⟩,
  ⟨2836323, 0x211802c11a3a313381240ca0250a0899438f02c⟩,
  ⟨2836330, 0x21185ac11a0eb1d18124196103182850c30f000⟩,
  ⟨2837559, 0x81842d606d05185a42423051e189145c7028⟩,
  ⟨2837563, 0x908c1d60230608e8c60a069140839c2cb02c⟩,
  ⟨2838055, 0x81840da267051852c2d22c713281a448b02c⟩,
  ⟨2838059, 0x1085ac1d60070128a9c78614b0b4899430f008⟩,
  ⟨2838061, 0x211808c0160eb050812474618913285941cf02c⟩,
  ⟨2838062, 0x2182041d616b03690842963850c48714507000⟩,
  ⟨2838158, 0x208e940da0eb1d1841c7860a5064861c38f000⟩,
  ⟨2838887, 0x3081b464a00d1c2819c0922c720081942c302c⟩,
  ⟨2838891, 0x681b41960eb02282342d2103163819c80302c⟩,
  ⟨2838893, 0x211802c0860eb1c2823404a1411828d0c2c702c⟩,
  ⟨2838894, 0x21188a41d604b06582342d20e30729004207000⟩,
  ⟨2839143, 0x30908c08600b1338e1428626514285842cf02c⟩,
  ⟨2839335, 0x10802c0da32506585a4842067051829c2cf02c⟩,
  ⟨2839339, 0x10908c0163a3075840c04a0290c3899450b02c⟩,
  ⟨2839341, 0x211808c0160451c283ac04a0a31328a1468702c⟩,
  ⟨2839342, 0x21181144520cb07582340ce1690819004407000⟩,
  ⟨2839367, 0x81848463a51d18194286285131829c38b028⟩,
  ⟨2839395, 0x82340da26706585042d210316389942cf02c⟩,
  ⟨2839397, 0x21185ac11a04b065899c7461410818824443000⟩,
  ⟨2839398, 0x21185ac19608d025899c2d214320081942c3000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part037Safe : Family 1 12 odd12Part037 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part038 : List Profile := [
  ⟨2840631, 0x58c9420206d043818c5ca0492108b8415302c⟩,
  ⟨2840635, 0x10800c0da0eb0708b940d602b1608a145c702c⟩,
  ⟨2841127, 0x30810c0da00b13380a42d23c3015859c38b02c⟩,
  ⟨2841131, 0x808c84616b012899c74602b142871448b008⟩,
  ⟨2841133, 0x211810c04600b07580945ca02b14282a45c302c⟩,
  ⟨2841134, 0xa10b581b464a0492108e8c30e2450e2c00200900a⟩,
  ⟨2842935, 0x181b405a04304685a4802067094861468302c⟩,
  ⟨2842939, 0x181b405a0490468e1460a109094848444b02c⟩,
  ⟨2842971, 0x81b405a0c11c2823434e0e5094819c68702c⟩,
  ⟨2842983, 0x3081b401602d0a08e8c0ca0491828d8c68302c⟩,
  ⟨2842987, 0x211802c05a3a301282340ca0490a08c1468302c⟩,
  ⟨2842989, 0x21183ac04604300682ac60a0c71128d842c302c⟩,
  ⟨2842990, 0x21183ac2d604b0468e141c640106384242c3000⟩,
  ⟨2842995, 0x3680b411a00d1c281240ca063200819c58f02c⟩,
  ⟨2844727, 0x818405a10103685a40562c71818b8c48b02c⟩,
  ⟨2844731, 0x1180b401606d06081245ca02b0948b8c60702c⟩,
  ⟨2846775, 0x10802c0da02d080818c70a3051a184a450b02c⟩,
  ⟨2846779, 0x10802c0da02d070818c70a3051a184a450b02c⟩,
  ⟨2846811, 0x1081b405a063006838470a2c70d3891c60702c⟩,
  ⟨2846823, 0x81840da02d0a081942d22c71828d0c6c302c⟩,
  ⟨2846827, 0x1081b401a02d1c285040ca0c7163900460702c⟩,
  ⟨2846829, 0x211810c01602d04385041560c72008d8460302c⟩,
  ⟨2846830, 0xb581b4096141192821c7460a30639084683000⟩,
  ⟨2846835, 0x1081b401602d0808e140c64010948c0450b02c⟩,
  ⟨2846838, 0xb581b464a04b04385047460a30639084683000⟩,
  ⟨2847015, 0x81b405a087033832c2d218520084246c702c⟩,
  ⟨2847019, 0x36802c08a02d043832c2d206708490046c702c⟩,
  ⟨2847021, 0x211808c01604501682841563050b38c8450b02c⟩,
  ⟨2847022, 0x2281b41d616b033832c74608d21084242c7000⟩,
  ⟨2847047, 0x1081b405a00d0328e8c30a0cb033869c6c702c⟩,
  ⟨2847051, 0x3680b408a00d0638e140ca08d163819c80302c⟩,
  ⟨2847053, 0x211808c05a0a1006812c1560e5123869c6c302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part038Safe : Family 1 12 odd12Part038 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part039 : List Profile := [
  ⟨2847054, 0x2283ac14206d1148e140d608d033889434f000⟩,
  ⟨2847075, 0x81b405a1411c2823418e1091638c142cf02c⟩,
  ⟨2847077, 0x21185ac096141016809411a385084891c34f000⟩,
  ⟨2847078, 0x3685ac10e325024832c7460672108584213000⟩,
  ⟨2847081, 0x21181142d60eb065840c11a0e30b49004603000⟩,
  ⟨2847082, 0x21181142d60eb06582342060e30b49004603000⟩,
  ⟨2847084, 0x21183ac14204b114838c11a38520086142c7000⟩,
  ⟨2895085, 0x2192046ca00504580b434e0250d28a8431302c⟩,
  ⟨2906574, 0x2508e9408a0cb036823458e1050338b8c387000⟩,
  ⟨2906586, 0x2508e9408a08d06581b40d6107033891c507000⟩,
  ⟨2907022, 0x2508e9408a0a103682342922c705488845c3000⟩,
  ⟨2907191, 0x1910c0862e704381b42d206b0908b8c54301c⟩,
  ⟨2907195, 0x10800c1d60e103685a458e0e71828b8c0d302c⟩,
  ⟨2909495, 0x18d9405a10102482342520ab1828d0430b02c⟩,
  ⟨2911047, 0x818490236501681940ce0a70d38d8434702c⟩,
  ⟨2911287, 0x30802408602d0368b1c2d214b1828d040d302c⟩,
  ⟨2911291, 0x808c9020c101681b40562e3140890c6c302c⟩,
  ⟨2911511, 0x1808488636517382ac2520671a0870c30b008⟩,
  ⟨2911789, 0x21808c6ca48100383ac0560251b08a8450702c⟩,
  ⟨2913335, 0x818405a10103685a460a2c509481a464302c⟩,
  ⟨2913339, 0x808c18206d0b480b458a30503484a464302c⟩,
  ⟨2913837, 0x2182046ca00716383ac2d218901489942cb02c⟩,
  ⟨2917303, 0x92047c60ad095823404e0cb053819c383020⟩,
  ⟨2919283, 0x2408b9c01a12b0d4811c10a0cb01581940cf020⟩,
  ⟨2920054, 0x250810c15a12b0448e0c2962a50628494313000⟩,
  ⟨2925493, 0x21910c11a48105684ac1962c5053851c383000⟩,
  ⟨2926359, 0x8f8c6ca0ad04282ac54a0630148984547008⟩,
  ⟨2926407, 0x8d9405a08d0658a940ca2270d3850c30b02c⟩,
  ⟨2926963, 0x8d9411222708080b4252383031849c44702c⟩,
  ⟨2927707, 0x920404612b06080b40562c5102869454702c⟩,
  ⟨2927726, 0x250810c6ca0ad0448a9418e3830718584547000⟩,
  ⟨2927734, 0x2508d9415a0890238e0c54a0c70518504547000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part039Safe : Family 1 12 odd12Part039 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part040 : List Profile := [
  ⟨2927895, 0x8f8c15a481095832c11a067054881430b008⟩,
  ⟨2927943, 0x108d9490200d016819418e383033881c30b02c⟩,
  ⟨2933607, 0x6818490206d0d481247420650a08e0c38b02c⟩,
  ⟨2935131, 0x92040da0c101183ac5c60e50e18c1470302c⟩,
  ⟨2935399, 0x30920401a06d0d481242820a31d0899434b02c⟩,
  ⟨2935623, 0x1092040da00d0d4832c0560651d0870c0cf02c⟩,
  ⟨2936087, 0x928415a06d163832c11a02b054819c447008⟩,
  ⟨2936091, 0x83ac0da0e1163832c44e08d0158b8c38702c⟩,
  ⟨2936093, 0x3811414212b075889c11a2c70a58e0c40b02c⟩,
  ⟨2941239, 0x18d9411a02d08081241561290c28c1468302c⟩,
  ⟨2941287, 0x681840da4810a0819405a04918288946c302c⟩,
  ⟨2941299, 0x181b490208901681240ca1211828e8468302c⟩,
  ⟨2941767, 0x10803490206d01681941961a71d086140cf02c⟩,
  ⟨2941797, 0x2182b46ca08d016831c58e0ab053851c707000⟩,
  ⟨2942231, 0x84ac15a02d055818c11a2c70a58c14683008⟩,
  ⟨2942262, 0x21928415a365046831454a3830c2851c2c7000⟩,
  ⟨2942727, 0x81b49020ad1f1823419614b053898438b008⟩,
  ⟨2943031, 0x30802408602d0368b1c2421691828b8c6c302c⟩,
  ⟨2943035, 0x10802405a06d0708b1c0c61691828b8c6c302c⟩,
  ⟨2943067, 0x10920425602d03180241c23051628d0424f02c⟩,
  ⟨2943079, 0x3080340863650a08b1c05a169182881c34b02c⟩,
  ⟨2943083, 0x10920401a06d01681942820c71828b146c302c⟩,
  ⟨2943085, 0x68d9490208902480b42820250828c146c302c⟩,
  ⟨2943086, 0x2408d945ce0a102482241d60e30b08c14683000⟩,
  ⟨2943091, 0x920411210103680b40c63051d0869450702c⟩,
  ⟨2943094, 0x25082246ca2e7023850414630506384a4683000⟩,
  ⟨2943255, 0x82b47c612b0318b1c15608d03382a4683008⟩,
  ⟨2943303, 0x92046ca02d04481940ce0c7015881c68302c⟩,
  ⟨2943315, 0x92040da02d04681940ce02b063889468302c⟩,
  ⟨2944023, 0x818415a12b016852c1562c70158d04547008⟩,
  ⟨2944027, 0x808c18248103680b40562811218d0474302c⟩,
  ⟨2944029, 0x118284256481004811c05a02b1628d0454702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part040Safe : Family 1 12 odd12Part040 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part041 : List Profile := [
  ⟨2944046, 0x40928415a049036852c1462a51c18a84313000⟩,
  ⟨2944054, 0x30928415a04905184840da3831528a84743000⟩,
  ⟨2944058, 0x1d2928401210102384ac0c62a50738a84743004⟩,
  ⟨2944263, 0x82b40da4811f1832c11a0670c282a4447008⟩,
  ⟨2944275, 0x10800c94206d17384a40560670e18894683008⟩,
  ⟨2944277, 0x250802474a047095832c11a1471528614153008⟩,
  ⟨2944278, 0x2508e94012047095832c11a2a50a382a430b008⟩,
  ⟨2950071, 0x908c88616b0468e142020c90f0829c2c7020⟩,
  ⟨2950887, 0x22181840861e90058e1478614b12085842cb02c⟩,
  ⟨2950967, 0x211910c0160430308e1429616511084940d302c⟩,
  ⟨2950971, 0x908c88608d0608e14296165110839424b02c⟩,
  ⟨2951015, 0x908c88616b0468e14146067012888414f020⟩,
  ⟨2951022, 0x211910c08616b040803470a14b100858c313018⟩,
  ⟨2951995, 0x908c2d626704680ac1c22e5012888424b020⟩,
  ⟨2952087, 0x1808404e1e913380ac5ca3c305482943c302c⟩,
  ⟨2952091, 0x180845ce4810f4899c04e02b014870c3c3020⟩,
  ⟨2952093, 0x287a4902047133809c11a02b054832c44302c⟩,
  ⟨2952507, 0x908c9420c1046852c05624515085942c702c⟩,
  ⟨2952605, 0x211910c00e045046852c5ca027064888c3c302c⟩,
  ⟨2952633, 0x221908c2d60470a5823470a0c3081888c3c7000⟩,
  ⟨2952759, 0x211818408600b133852c5ca02b120849424f02c⟩,
  ⟨2952763, 0x10908c4ce00706080ac2962e51208a8424f02c⟩,
  ⟨2952861, 0x40811c00e1e9133809c5ca02b1e1852c48302c⟩,
  ⟨2953911, 0x21180840062671c2882404e1670f2849424302c⟩,
  ⟨2954151, 0x22180843d200b1c28f0c04a0a7051859c14b02c⟩,
  ⟨2954663, 0x910c0c21e91c2809c0d60a503485942cf02c⟩,
  ⟨2954669, 0x221802c08a1e90458e141423c3052859c38302c⟩,
  ⟨2954807, 0x211810c0c200b1338e1441214b09289040d302c⟩,
  ⟨2954811, 0x10908c4ce00b0608e141d214b034890424b02c⟩,
  ⟨2954870, 0x211810c0c216b1338e142962090928904313000⟩,
  ⟨2954909, 0x70f4822c70a0e91e18384186247130c0b2005028⟩,
  ⟨2954919, 0x10908c00a2671c2828c192209034859c4c302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part041Safe : Family 1 12 odd12Part041 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part042 : List Profile := [
  ⟨2954933, 0x21908c88616b0458e1418a14b0928624483000⟩,
  ⟨2954982, 0x21910c84616b1c2832411614b0c48684483000⟩,
  ⟨2955047, 0x211810c0c200b1338e140ce209034859c2c702c⟩,
  ⟨2955051, 0x908c88608d0818e140ce0250c3859c4c302c⟩,
  ⟨2955053, 0x211810c10216b003899c2963850748624443018⟩,
  ⟨2955054, 0x250908c08616b0338234196209123861c2c7000⟩,
  ⟨2955447, 0x211910c04200b172828c0c60a5170859c24f02c⟩,
  ⟨2955831, 0x908c0c216b13384040562e50b3849424f014⟩,
  ⟨2955835, 0x908c88616b060808c5ca1670c3849424f014⟩,
  ⟨2955927, 0x180849021e9133809c0560a9052891424f02c⟩,
  ⟨2955931, 0x908c046267013891c0c62e5074879424b02c⟩,
  ⟨2955933, 0x282049020470f4899c04e02b054879448b02c⟩,
  ⟨2956075, 0x211910c016045046840c04a067172859c44702c⟩,
  ⟨2956167, 0x1080149021e901380ac4ce0cb123881c38702c⟩,
  ⟨2956171, 0x808c9021e9133809c0560cb123870c40f02c⟩,
  ⟨2956173, 0x211928408a2e7013822c1920a9104851448b000⟩,
  ⟨2956174, 0x22181141422e724087a41160a90a2880c48b000⟩,
  ⟨2956343, 0x211800c8861010438b9408e2e114082a40d302c⟩,
  ⟨2956347, 0x10908c8860070708b940c62e1140859c24f02c⟩,
  ⟨2956445, 0x211910c00e08b0238b9404e0c30a587943c702c⟩,
  ⟨2956455, 0x910c3d208b172828c2960251e1860c50302c⟩,
  ⟨2956461, 0x211810c8860230058b941920a90c185943cb02c⟩,
  ⟨2956469, 0x21910c2d608b24087a41860a90a2891440f000⟩,
  ⟨2956473, 0x22192041162e702387a41860270a2839c48f000⟩,
  ⟨2956587, 0x211910c0160450468b94206025033859c44702c⟩,
  ⟨2956679, 0x910c0c20270f48b942963c30c1870444702c⟩,
  ⟨2956683, 0x910c9021e9013852c19608d111860c38302c⟩,
  ⟨2956685, 0x211910c08a0a1173822c2963850e08a043c7000⟩,
  ⟨2956686, 0x221828408a2e7240822c3d214b0f08a041cf000⟩,
  ⟨2956707, 0x908c88614b172823404e0c90c1888c38302c⟩,
  ⟨2956713, 0x221811490216b0f4852c11a0cb081888c3c3000⟩,
  ⟨2958261, 0x21910c2d636504692041960a50c3880424b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part042Safe : Family 1 12 odd12Part042 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part043 : List Profile := [
  ⟨2960151, 0x1910c6ca2e702382140ce2e50c284a4447008⟩,
  ⟨2962077, 0x504282843d23850748b142521e5053c0b2005028⟩,
  ⟨2962101, 0x21910c2d6365012822c70a3c30a28494247000⟩,
  ⟨2962341, 0x21910c2d64811b282341921490c38704443000⟩,
  ⟨2963511, 0x10910c84616b08080240c62e517082a424f014⟩,
  ⟨2963515, 0x908c2d602301683045ca02b170859c24f014⟩,
  ⟨2963613, 0x2820405a04724087a4056027190891c3cb02c⟩,
  ⟨2963629, 0x21908c01602301680ac1560c9190859c3cb02c⟩,
  ⟨2963637, 0x2185ac05a08b1b28e141921451048f0c247000⟩,
  ⟨2963641, 0x21180b408e08b1738e14056145013832448f000⟩,
  ⟨2963991, 0x3173920410a047015899c052247160c0aa011014⟩,
  ⟨2963995, 0x18d945ce0e1042920408e2670158b0448b014⟩,
  ⟨2963997, 0x4080246ca2e7070811c90202b133898c24b014⟩,
  ⟨2964013, 0x21908c94200b173821c0560250a482a4603014⟩,
  ⟨2964021, 0x21910c016365173821c9020250a4861c24b014⟩,
  ⟨2964025, 0x60910c6ca00b173811c9020870908494643014⟩,
  ⟨2964231, 0x81846ca2e7015899c0d60671728884407008⟩,
  ⟨2966375, 0x818488616b0368e14786065033829c2c7020⟩,
  ⟨2966382, 0x208e9494200d036832c78610303388841cb020⟩,
  ⟨2966839, 0x423005810c70a08d0a58c140c61650b1c0b2051012⟩,
  ⟨2966843, 0x21183ac01608d06081142d23050a585941cf02c⟩,
  ⟨2967335, 0x10908c0162670a58e1414602513281a444302c⟩,
  ⟨2967339, 0x581b490208d075852c2060cb024899430f02c⟩,
  ⟨2967341, 0x211810c2d6443046852c196169100861c38b000⟩,
  ⟨2967342, 0x1d2810c0da4810a583ac11a0cb0c387144c3000⟩,
  ⟨2968462, 0x1d2811490206d08382344ce1490548324443000⟩,
  ⟨2968631, 0x910c0c206d05184842d22451718f0c54302c⟩,
  ⟨2968635, 0x808c1d60c124081b460a2e30738a040d302c⟩,
  ⟨2968855, 0x1808494206d1738b1c0ce02b0548914447008⟩,
  ⟨2968859, 0x81b41d648107082341962e30158a8438702c⟩,
  ⟨2968861, 0x211801c08e0eb05082342962e5182839444702c⟩,
  ⟨2968974, 0x1d281149020eb0f4841c11a0cb0528b8c383000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part043Safe : Family 1 12 odd12Part043 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part044 : List Profile := [
  ⟨2968988, 0x1d2928484604707082341920a90728a0c48b000⟩,
  ⟨2969127, 0x30802c0da481133828c29604913289140d302c⟩,
  ⟨2969131, 0x211808c00e16b07580940922e51328b8c0d3008⟩,
  ⟨2969133, 0x21908c0464430b583142d2189171891438b000⟩,
  ⟨2969134, 0x4092840da2e70a581241462c7182891430f000⟩,
  ⟨2969230, 0x208e940da4810a5899c20e0c90738624483000⟩,
  ⟨2974007, 0x1810c0da02d04684842d23050948d0444b02c⟩,
  ⟨2974055, 0x8d9405a14104681941563050638d0458f02c⟩,
  ⟨2974067, 0x1081b401202d08092040c61a71a0889460702c⟩,
  ⟨2974535, 0x108d9401a02d03282ac1961a71b186140cf02c⟩,
  ⟨2974565, 0x218e9484608d133832c2820ab162888438b000⟩,
  ⟨2975799, 0x818420202d03680ac2d21291628d0460702c⟩,
  ⟨2975803, 0x808c05a0c103680ac2d22c50948d0460702c⟩,
  ⟨2976023, 0x1808488606d17392040ce185054888c48b008⟩,
  ⟨2976301, 0x1185ac6ca04907580949020a3182861c6c3000⟩,
  ⟨2976519, 0x81840da2e713380ac58e0671728884153008⟩,
  ⟨2982327, 0x1f1802c086481095822c7820cb09187040cf02c⟩,
  ⟨2982363, 0x1080342564810d48e0c0ca3c103186840cf02c⟩,
  ⟨2982583, 0x10920401612b13380942023c11c1848c24b02c⟩,
  ⟨2982631, 0x81843d23851f08f0c352065052868414f02c⟩,
  ⟨2982711, 0x5810c2562671f08f0c10a063113880405302c⟩,
  ⟨2982759, 0x908c0c21a91138f041463830a1829c44302c⟩,
  ⟨2982771, 0x84ac9021a9042819404a3c11c1861c0cf02c⟩,
  ⟨2982807, 0x920404e12b13382147820631c187840cf02c⟩,
  ⟨2982823, 0x1080147c64810f4809c1963c105387842c702c⟩,
  ⟨2982835, 0x10800c2562671f0809c786227014848c38302c⟩,
  ⟨2982837, 0x21908c2d608d1338f841962270908704443000⟩,
  ⟨2982838, 0x2185ac8462670468f841962270908704443000⟩,
  ⟨2983278, 0x21182b408a0a10d48f8470a08d0a3858c40b000⟩,
  ⟨2983325, 0x1f1801c256045240808c04e0cb1e088143c702c⟩,
  ⟨2983367, 0x10908c01a1a91c28f840ca0a506486840d302c⟩,
  ⟨2983371, 0x2100386a41963e10328a9444e0e3034c0b2055014⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part044Safe : Family 1 12 odd12Part044 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part045 : List Profile := [
  ⟨2983373, 0x5681141421a90f482347c23851528294383000⟩,
  ⟨2983374, 0x56828408a1a90f48f8470a2a50468294383000⟩,
  ⟨2983542, 0x2182b490212b04483147062670928f04283000⟩,
  ⟨2983623, 0x81843d23850d48f840ca3c30d0829414f02c⟩,
  ⟨2983654, 0x21908c9420ad0648e0c1160a51e08604347000⟩,
  ⟨2983703, 0x908c15a3e3042889c2960cb13088140d3008⟩,
  ⟨2983734, 0x21908c15a08d1338f8470a0c5090898424b000⟩,
  ⟨2983751, 0x1211818444e0650a58e0c4c2069102c0b205100e⟩,
  ⟨2983782, 0x211810c9420ad06582347c21470b1868c30f000⟩,
  ⟨2984251, 0x211802c7c6023022889c206025111891478302c⟩,
  ⟨2984503, 0x10802c25648113384040c63e1092891424f02c⟩,
  ⟨2984727, 0x1211899c0c63e1046889c0522010e1c0b2011016⟩,
  ⟨2984755, 0x10908c016267080889c0560cb1e088042c702c⟩,
  ⟨2985239, 0x908c9420ad0a5832c05608d1508814387008⟩,
  ⟨2985243, 0x908c7c60c1046852c44e205072891438702c⟩,
  ⟨2985245, 0x38f8c08a0a1095920411a14b150881448b02c⟩,
  ⟨2985274, 0x211910c2d6045046852c44e0c50818914447000⟩,
  ⟨2985495, 0x1808415a3e3095920454202905488140d3008⟩,
  ⟨2985526, 0x211840410a047173899c0c63e11c28a84483000⟩,
  ⟨2990317, 0x2182b401a36505582247060c91b182942c3028⟩,
  ⟨2990391, 0x103084ac1561211c184a4146225181c0b205101a⟩,
  ⟨2990439, 0x10908c01a0ab0a0819405a0c71c18c0c44b02c⟩,
  ⟨2990451, 0x10803425610101280b444e3830948f0430b02c⟩,
  ⟨2990517, 0x21822c886423056832c14a2270c28704783000⟩,
  ⟨2990773, 0x2185ac84608b01280b470a3e1052848c607000⟩,
  ⟨2990821, 0x2182b494236504583247863830528604347000⟩,
  ⟨2990871, 0x818415a12b13382ac7c21850148d8c24b008⟩,
  ⟨2990901, 0x21908c2d64a101282347c21490c3888424b000⟩,
  ⟨2990919, 0x1080346ca02d032832c1561a71b1819c30b02c⟩,
  ⟨2990931, 0x10803425648103180b40ca383033868c78302c⟩,
  ⟨2990949, 0x21908c2d608d065899c1561471f088842c3000⟩,
  ⟨2990961, 0x16b09580944ce38508184a47c2141181c00a001004⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part045Safe : Family 1 12 odd12Part045 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part046 : List Profile := [
  ⟨2990997, 0x4430568d9404e0cb0528f0c44e1c10c3c00a001004⟩,
  ⟨2991013, 0x21908c94216b046832c7c21870a3858c403000⟩,
  ⟨2991025, 0x16b095899c1963e1090840c44e3c3100c00a001004⟩,
  ⟨2991028, 0x2185ac846267046832c7c2227090858c403000⟩,
  ⟨2992183, 0x103084ac2420a30558e0c2522c5181c0b205101a⟩,
  ⟨2992187, 0x23095802405a0c10238b940562c5181c0b2035024⟩,
  ⟨2992407, 0x908c15a3e3033832c15608d0c2888c153008⟩,
  ⟨2992435, 0x2118024202047016818c11a2271c1888c44b02c⟩,
  ⟨2998583, 0x21056802c0da101031889c7063a10b1c0a204901a⟩,
  ⟨2998587, 0x21036802c1d610303185a47063a1033c0b204901a⟩,
  ⟨2998619, 0xd09581140ca08d065889c58e3e1071c0b205100e⟩,
  ⟨2998631, 0x1080340da1a906581942d23e10338f0c2c302c⟩,
  ⟨2998635, 0x681b41d6023024832c2062271f08f0c1cb02c⟩,
  ⟨2998637, 0x211803415a04506586a41c61690818c14783004⟩,
  ⟨2998638, 0x6908c74a04906586a41c60651138584783004⟩,
  ⟨2998643, 0x1080340da1a9032832c2d23e11e185840cf02c⟩,
  ⟨2998710, 0x2508e9484608b024832c20e1230e08f0428f000⟩,
  ⟨2998734, 0x22928415a08b0f4832c14a1071f08f0c383000⟩,
  ⟨2998746, 0x1d2811425608b24083ac1961071e0851c383000⟩,
  ⟨2998887, 0x81840da16903286a47863e1014829c38b02c⟩,
  ⟨2999014, 0x5681240da481221822c1921491e0841c303000⟩,
  ⟨2999079, 0x10802c0da4811f1828c1960a71d0819c44302c⟩,
  ⟨2999111, 0x81849423a5036819458e0a71d080a438b014⟩,
  ⟨2999139, 0x1080340da0650d4832c2d21411f08f0c38b02c⟩,
  ⟨2999141, 0x21908c94216b046832c2863e10c3888438b000⟩,
  ⟨2999142, 0x211810c94216b06582342863e10c3888438b000⟩,
  ⟨2999206, 0x250908c2d6049046832c2061871f0880428f000⟩,
  ⟨2999575, 0x105684ac0c62c71c2852c11a205182c0a201100e⟩,
  ⟨2999579, 0x184ac1d6045070823458e2271028f841cf02c⟩,
  ⟨2999581, 0x381142560a1075823444e2c7102852c70702c⟩,
  ⟨2999598, 0x21185ac08a0eb050823428e3851f088142c7000⟩,
  ⟨2999606, 0x2082b494212b065840c58e3e10a38814313000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part046Safe : Family 1 12 odd12Part046 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part047 : List Profile := [
  ⟨2999610, 0xb5908c1d604506082342d214b1028c141cf000⟩,
  ⟨2999694, 0x250908c08a0ad083829411a3e106488141cf000⟩,
  ⟨2999708, 0x250908c08a0ad046841c14a3e110283241cf000⟩,
  ⟨2999718, 0xb5910c09206d0468e14296103064860c54b000⟩,
  ⟨2999724, 0x21181142d60a107582342963851028c142c7000⟩,
  ⟨2999732, 0x2185ac88608d0f4832c2961691528704307000⟩,
  ⟨2999736, 0x21185ac09208d075852c70a0c3081881460b000⟩,
  ⟨2999974, 0x21185ac886049062828c1163850a586243c7000⟩,
  ⟨3000071, 0x81848460ad1f18e1429626110287140d3008⟩,
  ⟨3000102, 0x25082b40da0490658234296103163861c60b000⟩,
  ⟨3000375, 0x30928401606d090828c0923051718f0c48b02c⟩,
  ⟨3000379, 0x2100581b41c20630b48c145c63c3122c0b205100e⟩,
  ⟨3000599, 0x928415a06d163819c05608d06582a4447008⟩,
  ⟨3000603, 0x81b41d60e124082341ca0cb171870c60b02c⟩,
  ⟨3000605, 0x21182b408e0a11f182341ca14717282a4447000⟩,
  ⟨3000871, 0x81840da0ad0518b1c2d20290538994743028⟩,
  ⟨3001095, 0x92840da0ad163823419602b033870c5c7008⟩,
  ⟨3001367, 0x301084ac7c64810a58a8448a205034c0b201100e⟩,
  ⟨3001371, 0x808c1820eb036920460a281171839c0d302c⟩,
  ⟨3001373, 0x11801c14204709592041d602b1508b8c70302c⟩,
  ⟨3001390, 0x21820474a06d07592042962a10c4839c507000⟩,
  ⟨3001398, 0x30810c88606d0908b9c2d22a50548914543000⟩,
  ⟨3001402, 0x583ac092101240818c0da2e7182839c5c7004⟩,
  ⟨3001607, 0x928415a06d0658b1c05608d03382a4447008⟩,
  ⟨3001611, 0x10801c0da0eb173832c29622715280ac503008⟩,
  ⟨3001613, 0x211828408a3a5075823428e3851028a04153000⟩,
  ⟨3001614, 0x211828474a045075851c11a3851408814153000⟩,
  ⟨3001619, 0x10800c94206d1738b1c0ce02b122870c5c7008⟩,
  ⟨3001621, 0x4a105684ac19608d0a38b1c0560a9102c002005008⟩,
  ⟨3001622, 0x20800c15a4430368b1c28e3850548a0c313008⟩,
  ⟨3001625, 0x608e9408e0eb095920411a1470728b8c1cf000⟩,
  ⟨3001626, 0x1d2908c1820470758234296227072839c507000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part047Safe : Family 1 12 odd12Part047 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part048 : List Profile := [
  ⟨3001628, 0x2118e9408e0e1075823444e0cb07282a4507000⟩,
  ⟨3001863, 0x81840da0ad2408f8c0520a915081a4507008⟩,
  ⟨3001894, 0x30928415a06d024828c2922c7182861c783000⟩,
  ⟨3015607, 0x1221918411a027065819c14e2210e0c0b2055020⟩,
  ⟨3016423, 0x910c54e461045852c04a0a3130878c0d302c⟩,
  ⟨3016503, 0x910c8c22a7046852c0c6109130880424b02c⟩,
  ⟨3016507, 0x221800c8c22a7046811421214b130880424b02c⟩,
  ⟨3016551, 0x22181848c22a7006812c29626105181a440302c⟩,
  ⟨3016558, 0x22188a49022a702582342960c5072840c483000⟩,
  ⟨3017179, 0x1221918411a0cb013819c4461230d0c0aa059020⟩,
  ⟨3017531, 0x1221918411a0cb072840c0ce201111c0aa059020⟩,
  ⟨3017587, 0x1221918411a0cb032868c0ce2230b0c0aa059020⟩,
  ⟨3017623, 0x1230809c19602b045819c152221093c0aa059028⟩,
  ⟨3017627, 0x122191841160e1065839424a221093c0aa059020⟩,
  ⟨3017629, 0x443002918408a08d013832c24a2230f0c0aa059020⟩,
  ⟨3017959, 0x221818454e461006810c296281103878c2c302c⟩,
  ⟨3017965, 0x2218b9c9022a7025828411614b140860c343000⟩,
  ⟨3018043, 0x1153918411a0c10a580ac5421650b1c0b2051012⟩,
  ⟨3018091, 0x221918454e00d04681142960250328a842c702c⟩,
  ⟨3018141, 0x2218a9c8c20070238234296027061878c44702c⟩,
  ⟨3018169, 0x221920454e229046811c296027061878c387000⟩,
  ⟨3018183, 0x221818454e461006812c296065140881c30302c⟩,
  ⟨3018187, 0x461006832c09614b04680ac0ca2810d0c0b2055028⟩,
  ⟨3018189, 0x22192040960a11148a9c11a14b0728784387000⟩,
  ⟨3018190, 0x22192044522a7050812c29608d0728784387000⟩,
  ⟨3018295, 0x1910c0862a723082142962a112085940d302c⟩,
  ⟨3018299, 0x10910c8c22a700383042962a112085940d302c⟩,
  ⟨3018343, 0x30910c01a4610218a9c1522a10a0890440f02c⟩,
  ⟨3018350, 0x2218b9c90204b153820c1420a90538904347000⟩,
  ⟨3018355, 0x22180348c22a7042812c0ca14b031898424f02c⟩,
  ⟨3018358, 0x2218b9c9022a702582142960c50828a0414f000⟩,
  ⟨3018397, 0x221811c8c22a7045801c14214b130878c31302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part048Safe : Family 1 12 odd12Part048 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part049 : List Profile := [
  ⟨3018439, 0x30910c8c200d153812c04e14b103860448302c⟩,
  ⟨3018446, 0x2218b9c1424810258a9c11614b140860c343000⟩,
  ⟨3018460, 0x2218b9c9022a7025830411614b140860c343000⟩,
  ⟨3020343, 0x1810c54e461192821c296209053898424b02c⟩,
  ⟨3020347, 0x910c8c22a7060821c296261034859424b02c⟩,
  ⟨3020406, 0x250818401a2a7025852c0ca209035898431302c⟩,
  ⟨3020583, 0x81848c22a7192819c4120a305389842cf02c⟩,
  ⟨3020587, 0x910c8c22a704684240ce025072859c2c702c⟩,
  ⟨3020589, 0x25088a408a0072208a9c14214b043880c50b018⟩,
  ⟨3020590, 0x25088a408a2a7050819c11a209035891c4c3000⟩,
  ⟨3020598, 0x250810c4522a7046818c0ce209035891c4c3000⟩,
  ⟨3020602, 0x25088a408a2a706082340ce209035891c4c3000⟩,
  ⟨3021274, 0x4432408b9c1960471238b0428a1090c0c0aa001004⟩,
  ⟨3021367, 0x3021918410e12113188245c2285054c0b2055028⟩,
  ⟨3021371, 0x1230830410a02b0b38b84052285101c0b2055028⟩,
  ⟨3021430, 0x44317392040c6047080821c4c60a9170c0aa001014⟩,
  ⟨3021467, 0x1230822c1c2063123898c1d21250f2c0b2055028⟩,
  ⟨3021611, 0x1230823421202501580a42ce2c10b1c0aa059028⟩,
  ⟨3021626, 0x4432408b9c08e0cb090842448e2c10e1c002055004⟩,
  ⟨3021682, 0x4432408b9c08e0cb0a0842448e2c10e1c0aa001004⟩,
  ⟨3021707, 0x1230832c11a02b084891c5821450e0c0aa059028⟩,
  ⟨3021722, 0x4432408b9c08e0c30a4842448e2c10e1c002055004⟩,
  ⟨3021879, 0x8a9c8c21010438c940c6281170882415302c⟩,
  ⟨3021883, 0x108a9c8c20070708c940c62810b38b841d302c⟩,
  ⟨3021934, 0x2218a9c5ce48102582842820871408594153000⟩,
  ⟨3021942, 0x2218a9c9022e7025821c0c614b140828c2cb000⟩,
  ⟨3022009, 0x38a9c886481173811c1860270a2891c5c3004⟩,
  ⟨3022123, 0x808c54e461192842404a02b0b38a842c702c⟩,
  ⟨3022138, 0x2218a9c45248102382340c6247033840c503000⟩,
  ⟨3022219, 0x461003832c08a14b08482341d21e3140c0b2055028⟩,
  ⟨3022243, 0x8a9c8c214b04380ac64a0250848a842c702c⟩,
  ⟨3022249, 0x250811454e229220852c04e08d062878c387000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part049Safe : Family 1 12 odd12Part049 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part050 : List Profile := [
  ⟨3022264, 0x2508a9c452441023852c11a0c30818a043c7000⟩,
  ⟨3024109, 0x21803454e48104180b458a1a7062862448702c⟩,
  ⟨3024183, 0x910c54e08d05584a421206703188942c702c⟩,
  ⟨3024231, 0x15380348c208d016812c34e0650a0809444b02c⟩,
  ⟨3025133, 0x1738d9409648104580b418e0270d280ac1c7000⟩,
  ⟨3025267, 0x1b2918411a00d02580b42020250d3861434b02c⟩,
  ⟨3025975, 0x308a9c08600923080b429602b140859454702c⟩,
  ⟨3025979, 0x108a9c8c200906080b405614b140859454702c⟩,
  ⟨3026011, 0x1b2803404646106080b409602b140849c34b02c⟩,
  ⟨3026023, 0x30803454e04322080b42960ab14081a448702c⟩,
  ⟨3026027, 0x1080348c22a7016819404a1a7162850454702c⟩,
  ⟨3026029, 0x173820c6ca481025828405a02b14086942cb000⟩,
  ⟨3026030, 0x221820c5ce481153812c18e10516285942c3000⟩,
  ⟨3026035, 0x108a9c8c202d080802434e2c5031859454702c⟩,
  ⟨3026038, 0x30910c6ca2e7240812c2822810e384142cb000⟩,
  ⟨3026093, 0x218b9c54e08b24080b40560c50528b14487000⟩,
  ⟨3026125, 0x1738d9490204b045831c05a027015838c34b000⟩,
  ⟨3026149, 0x173822c54e04b220831c05a14b01382ac307000⟩,
  ⟨3026153, 0x2508b9c54e04b045910418e0270a5860c343000⟩,
  ⟨3026156, 0x2218b9c9022a7050822c0962c5052860c343000⟩,
  ⟨3026199, 0x8a9c88202d08482ac2960630468a0448702c⟩,
  ⟨3026227, 0x18a9c8c202d023823421214b015890c50302c⟩,
  ⟨3026247, 0x1080346ca44101682ac19606503381a450302c⟩,
  ⟨3026275, 0x2308a9c01a08d02580b404a0650a0869c44b02c⟩,
  ⟨3026373, 0x114920454e04b04680b418e14b01380ac3c3000⟩,
  ⟨3028023, 0x1810c54e441016821c2420ab1628a1460302c⟩,
  ⟨3028027, 0x8a9c8c20e104380b40c62c50748a1460302c⟩,
  ⟨3028078, 0x2080348862a7240831c58a065071858454702c⟩,
  ⟨3028086, 0x1538034096101192910410e0ab0638b142c302c⟩,
  ⟨3028263, 0x8d94882087016832c1560670c2842450b02c⟩,
  ⟨3028278, 0x250810c452365046832c4120670c284a42c7000⟩,
  ⟨3029047, 0x81846ca10101680ac15632116084a450b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part050Safe : Family 1 12 odd12Part050 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part051 : List Profile := [
  ⟨3029051, 0x1b2808c18246100480b408e02b1908b0450b02c⟩,
  ⟨3029102, 0x218b9c886365240831c10e0e30b08b04643000⟩,
  ⟨3029110, 0x2218b9c6ca481023831c2820870518b04643000⟩,
  ⟨3029177, 0x1b2830405a2e7240811c10e02b0a28c84583000⟩,
  ⟨3029362, 0x2508d9408e229046832c0ce06b0c2869c20b000⟩,
  ⟨3031911, 0x22181b411a00d1d1832c58e14102581942c702c⟩,
  ⟨3031918, 0x1d281b411a0eb0658e8c0922c7084819c2c3000⟩,
  ⟨3032375, 0x1036823458e14b0b48c140c61090e3c0b2051012⟩,
  ⟨3032379, 0x183ac0da08d0228b1c2d23050a584241cf02c⟩,
  ⟨3032871, 0x81848862a71d18b1c0d210903388042c702c⟩,
  ⟨3032875, 0x46801c54e0eb1d1910421202502483940cf02c⟩,
  ⟨3032877, 0x1d2928411a2a705081242962c7100829c38b000⟩,
  ⟨3032878, 0x1d281b41d608d1d1812458e0cb033840c14f000⟩,
  ⟨3033703, 0x308b9c0da00d163812c2d206501480ac153028⟩,
  ⟨3033710, 0x173928410606d050812458e1610d28c14687000⟩,
  ⟨3033806, 0x173910c14204b0368e8c1162c7052860434b000⟩,
  ⟨3034167, 0x30108a9c58e0a31d1848460a283093c0b2051012⟩,
  ⟨3034171, 0x118a9c1d600706081247462c718281a42cb02c⟩,
  ⟨3034663, 0x81848862a7230828c29606915089042cb02c⟩,
  ⟨3034667, 0x92840462e7153809458e02b171890438b008⟩,
  ⟨3034669, 0x21808c5ce0eb153831458e3a30158714507000⟩,
  ⟨3034670, 0x2182045ce0eb03691042961690538a8438f000⟩,
  ⟨3034766, 0x208e9414206d07592042921891a18714503000⟩,
  ⟨3035502, 0x25088a40da0cb0248234882067072840c48f000⟩,
  ⟨3035610, 0x250812c45208d036832c20e4410a2891c303000⟩,
  ⟨3035943, 0x81840da3251d18b1c0520a7051899444302c⟩,
  ⟨3035947, 0x81b411a0cb0848e8c1d6441072819c2c702c⟩,
  ⟨3035949, 0x3a519292040920250a483942121c5123c002055004⟩,
  ⟨3035950, 0x25088a40da08d024832c0ce441072840c48f000⟩,
  ⟨3036006, 0x1d292840da0cb046812c2822c70818d0c443000⟩,
  ⟨3036215, 0x18a9c64a0870248b1c1461211d18c142cb02c⟩,
  ⟨3036219, 0x10800c0da0eb0708b1c2d23051a181a41cf02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part051Safe : Family 1 12 odd12Part051 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part052 : List Profile := [
  ⟨3036711, 0x8a9c64a087051852c04a2c70b4829c4cb02c⟩,
  ⟨3036715, 0x8e940462a7075809458e1690348d0c38b008⟩,
  ⟨3036717, 0x1d292841422a7024821c58e14b0c487142cb000⟩,
  ⟨3036718, 0x218e949422a7043852c18a2c7053871450b000⟩,
  ⟨3037239, 0x910c5ce101036821c0c62c70b48b8415301c⟩,
  ⟨3037243, 0x192845ce06d043838409206b0158b045c701c⟩,
  ⟨3037294, 0x418b9c0da0a1221812c58e3a30b08694507000⟩,
  ⟨3037302, 0x30910c5ce06d025850458e3a30518694507000⟩,
  ⟨3037402, 0x258b9c88608b036830c7461070a281ac34b000⟩,
  ⟨3037735, 0x81840da32523080a414602b0b38b0450702c⟩,
  ⟨3037739, 0x101191841d6025015898c5c61c5142c0b2055008⟩,
  ⟨3037741, 0x2e702483ac04a14905191047460a7160c002055004⟩,
  ⟨3037742, 0x25082845ce06d024852410e44105382a4583000⟩,
  ⟨3037798, 0x308b9c88606d02485247462c708285845c3000⟩,
  ⟨3038231, 0x301081b48c23250a580ac38e283150c0b2011012⟩,
  ⟨3038235, 0x10830454e007075918429602b1418a8424f02c⟩,
  ⟨3038237, 0x118a9c1820470758b9c90202b1608a0c153000⟩,
  ⟨3038247, 0x8a9c10e461192828c2960250158a045c302c⟩,
  ⟨3038251, 0x808c9422a7173809405606b150859c507008⟩,
  ⟨3038253, 0x2508a9c5ce0490438b1c18a14b05180ac5c3000⟩,
  ⟨3038254, 0x1d2928454e049043852c18a2c705186245c3000⟩,
  ⟨3038259, 0x18a9c20208719281ac08e1690158a845c702c⟩,
  ⟨3038261, 0x153821c8862e702484841460c51638e8c5c3000⟩,
  ⟨3038262, 0x153910c10e2e702484841462c70628e8c5c3000⟩,
  ⟨3038265, 0x38a9c5ce04908083ac58e3a306280ac5c3004⟩,
  ⟨3038266, 0x1d2928454e087080811c0c606b1608d0c50b000⟩,
  ⟨3038392, 0x38a9c5ce48102483ac18a1210838c14687004⟩,
  ⟨3039543, 0x181b411a02d080812460a1291d1861468302c⟩,
  ⟨3039591, 0x36803411a46101685041960650248c1444b02c⟩,
  ⟨3039603, 0x36823401a02d02491041963a3032819c30b02c⟩,
  ⟨3040311, 0x30810c01202d0368b1c2d214b18281a468302c⟩,
  ⟨3040315, 0x808c0da0c101691042d22c50348d0448702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part052Safe : Family 1 12 odd12Part052 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part053 : List Profile := [
  ⟨3040535, 0x8e9494206d04684240c6067094871c44b014⟩,
  ⟨3040551, 0x81b488202d046852c196169084861448702c⟩,
  ⟨3040563, 0x181b409208d0168404746129182861468302c⟩,
  ⟨3040565, 0x1d2812411a2a701683142422c71d18424487000⟩,
  ⟨3040566, 0x22188a40922a7046818c58e0ab0a5840c487000⟩,
  ⟨3041335, 0x30802408602d036848458e3050b48d845c702c⟩,
  ⟨3041339, 0x10802405a06d070818c58e1691828d845c702c⟩,
  ⟨3041371, 0x1180b40da0c102580247462c70158d8450702c⟩,
  ⟨3041383, 0x3081b401a02d0a0812c8820650b48d8458b02c⟩,
  ⟨3041387, 0x1081b401a02d23081942820c71828b146c302c⟩,
  ⟨3041389, 0x418b9c096365050910c58e0ab0b08694507000⟩,
  ⟨3041390, 0x1d2820c94204b1b28b1c18e161082881c683000⟩,
  ⟨3041395, 0x1080b40da1010048b1c0c61691828d845c702c⟩,
  ⟨3041398, 0x30910c5ce06d025850414612916285a4683000⟩,
  ⟨3041500, 0x1d29284096365045831c3022c707184146c3000⟩,
  ⟨3041516, 0x1d2812c6ca0eb045850418e2c7055828c6c3000⟩,
  ⟨3042327, 0x10910c01206d17391840c614b141871c543008⟩,
  ⟨3042331, 0x808c18206d01691047462811a0890c0d302c⟩,
  ⟨3042333, 0x11811c1822e715380b40562c71d18a0c487000⟩,
  ⟨3042343, 0x818488606d230828c2962430348a0468302c⟩,
  ⟨3042347, 0x11928400e2e7153812404a02b163890c5c7008⟩,
  ⟨3042349, 0x21808c5ce36501680ac18a2c70b4890c683000⟩,
  ⟨3042350, 0x1d282041d604903692042960a30c48a84683000⟩,
  ⟨3042355, 0x10802420202d1b285a458e02b0128d0454702c⟩,
  ⟨3042357, 0x4910c5ce0491b284849020c50518a84683004⟩,
  ⟨3042358, 0x30910c54e2e702484841461291d18a842cb000⟩,
  ⟨3042361, 0x1183040922e715380b40562c71d1890c2cb000⟩,
  ⟨3042362, 0x25083040120491738d948821210e38a842cb004⟩,
  ⟨3042476, 0x1d2810c54e0eb04583149020a50c482a4543000⟩,
  ⟨3043383, 0x1810c0da02d090821c58e1691828d8468702c⟩,
  ⟨3043387, 0x1081b401202d070818c2d22c71828d8468702c⟩,
  ⟨3043438, 0x1d281b40963250a0821c58e0a30638e8c683000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part053Safe : Family 1 12 odd12Part053 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part054 : List Profile := [
  ⟨3043446, 0x1d281b464a04b04385041462c70638e8c683000⟩,
  ⟨3043623, 0x8d9410e02d03380948821850b484246c302c⟩,
  ⟨3043638, 0x25088a4092365046832c0ce2090818614253000⟩,
  ⟨3043686, 0x25088a46ca08d06581240ce2c703288242c3000⟩,
  ⟨3043698, 0x2508234452365024832c41206716381942c3000⟩,
  ⟨3044375, 0x108e9494206d004818c2962c7142871c603008⟩,
  ⟨3044379, 0x1081b41c200903180b47462c71828a1464302c⟩,
  ⟨3044381, 0x231d283046ca02d16382ac50a2431a0c00a00100c⟩,
  ⟨3044391, 0x81848862a7163828c296169034890c2cb02c⟩,
  ⟨3044395, 0x8e940462a716380b404a1690348c042cf008⟩,
  ⟨3044397, 0x1d281241422a70438b1c05a14b0c482ac603000⟩,
  ⟨3044398, 0x1d292840922a70438b1c2960c50518624603000⟩,
  ⟨3044403, 0x10800c2022a701685a44122c509481a460302c⟩,
  ⟨3044405, 0x218e9405a0871b2848418a2c70b48d04547000⟩,
  ⟨3044406, 0x1d2928409236504384841460c51638d04547000⟩,
  ⟨3044409, 0x1d2812454e10124080b410e0c50c48b14603000⟩,
  ⟨3044410, 0x1d292840921010438a9c0c606b1628594547000⟩,
  ⟨3190215, 0x940411a2a5015889c2960c7013869434302c⟩,
  ⟨3193015, 0x28080040c20ab08080ac0d62c30f28b842cf02c⟩,
  ⟨3193063, 0x28080140c20ab02680ac04e06b0f28b842cf02c⟩,
  ⟨3193195, 0x940411a22706381940d60e3015889464302c⟩,
  ⟨3193287, 0x940411a0ab015819418e06b112819c64302c⟩,
  ⟨3201591, 0x280800c0421010b488240d61670538e0458302c⟩,
  ⟨3202139, 0x106084ac0560890358e841c61a5170c0b204d028⟩,
  ⟨3205467, 0x81b444e02d0468384056129063889468302c⟩,
  ⟨3206235, 0x101183040da02b0948724546341140c0b204d028⟩,
  ⟨3206427, 0x83040da02d11382342522870a5839468302c⟩,
  ⟨3206475, 0x81b405a22701582340ca0c7163852c68302c⟩,
  ⟨3217127, 0x81843d22671c281ac2162090b385044c302c⟩,
  ⟨3222843, 0x28083045ca04704684a400e02b0a5888c54302c⟩,
  ⟨3225783, 0x30810c01602d0f482ac0563630528c842cf02c⟩,
  ⟨3229499, 0x81b470a08d075830458e2650a5861c2c702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part054Safe : Family 1 12 odd12Part054 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part055 : List Profile := [
  ⟨3231287, 0x81b44ce2c7042899421614b0b4818c48b02c⟩,
  ⟨3231291, 0x10800c1d606d1638994216169014872430f02c⟩,
  ⟨3234359, 0x81840da2670b4842c0562c7014859c24b02c⟩,
  ⟨3234363, 0x808c1d606d0318b942162c7132872450702c⟩,
  ⟨3237179, 0x280800470a08d14384a40c61030b288940cf02c⟩,
  ⟨3237227, 0x1280823404a14b081869c682243072c0b204d024⟩,
  ⟨3237659, 0x10800c0da3850168a1c44a10b094861c0cf02c⟩,
  ⟨3237689, 0x28081142d60c5046852c2d2265094840c683000⟩,
  ⟨3238683, 0x180840da2e50168a1c216225094819c30f02c⟩,
  ⟨3238967, 0x30810c01202d03680ac2962c70b48d0454702c⟩,
  ⟨3238971, 0x808c18202d03680ac2d22c71718a8c48b02c⟩,
  ⟨3239195, 0x808c18206d0168b94056129112888c54702c⟩,
  ⟨3239447, 0x180840da02d0a58b9405610b0948a8450702c⟩,
  ⟨3239451, 0x10800c0da02b163852c5ca02d0858a0c48702c⟩,
  ⟨3239453, 0x290811c18202b133852c10a3850948a04607000⟩,
  ⟨3239469, 0x290810c04602b06280b458e169171890c6c3000⟩,
  ⟨3239477, 0x28085ac10a049062848425238508589945c7000⟩,
  ⟨3239481, 0x28083042d6047042852c252169132861c6c3000⟩,
  ⟨3240662, 0x29081040122671c2841c1863630a2882438b020⟩,
  ⟨3244983, 0x280802c7c20431c2823468a0c9052848c38302c⟩,
  ⟨3246999, 0x280800404e3e10468b9468a063033878438702c⟩,
  ⟨3248823, 0x10899c3d200b1c288240d6101031859c3cb02c⟩,
  ⟨3250359, 0x280818408600b17281ac0560a50938b842cf02c⟩,
  ⟨3250743, 0x8184256267172842c24206b104859c58302c⟩,
  ⟨3250839, 0x180844ce1e901381ac5ca2090528f0424702c⟩,
  ⟨3252663, 0x218e1405a08d1a280243d2287012889424302c⟩,
  ⟨3252699, 0x1c2802405a12b1a283047c2045044838c60702c⟩,
  ⟨3253143, 0x10801405a12b1c28f8404e345031878460702c⟩,
  ⟨3253173, 0x290813411a3e101280b444e129013829430f000⟩,
  ⟨3254039, 0x1808405a3850958f84216185094819c40b02c⟩,
  ⟨3254087, 0x29080040c202d1c2852c2161a7053868c487024⟩,
  ⟨3254455, 0x10802c05a12b1a2840415602b0648f0448b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part055Safe : Family 1 12 odd12Part055 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part056 : List Profile := [
  ⟨3254587, 0x80b425608d1a2809444e0e1015891444b02c⟩,
  ⟨3254679, 0x10800c04e02d1a287a415602b0528f0448b02c⟩,
  ⟨3254707, 0x5823420202d02384ac68a3e1113818c48b02c⟩,
  ⟨3255575, 0x280800c15a047172823454a2870c2819c153008⟩,
  ⟨3255579, 0x1811c05a0e109582347c22a511389141cb02c⟩,
  ⟨3255581, 0x60811c15a02d095823470a3451f0851c30b000⟩,
  ⟨3256503, 0x1080b40160ab09584047c20630948c8460702c⟩,
  ⟨3256539, 0x822405a38507084ac0c61291e083a460302c⟩,
  ⟨3256551, 0x81843d20ab0168d142820651e0869c58702c⟩,
  ⟨3256557, 0x28082b409a34504482ac1923e10a0828c3cb000⟩,
  ⟨3256983, 0x10801415602d0958f84216063094898c60302c⟩,
  ⟨3257013, 0x29080b409a0870558f84192363013851430f000⟩,
  ⟨3257435, 0x830411212b0168e1429612907481a460302c⟩,
  ⟨3257879, 0x280800c04214b1c2842c41206b130829c48702c⟩,
  ⟨3258423, 0x818425610101682ac0561291e08b0464302c⟩,
  ⟨3258427, 0x1184ac01602d060811c5ca02b0948f045c302c⟩,
  ⟨3258519, 0x2818405a02709582ac09a02b0948f045c302c⟩,
  ⟨3258535, 0x2818405a0ab0f480ac68a027026859c3cb02c⟩,
  ⟨3258547, 0x1080b420200b0958b9404a02b0948f045c302c⟩,
  ⟨3258549, 0x2185ac05a0c304387a468a3851f0851424f000⟩,
  ⟨3258550, 0x280810c2d60ab04384840d60c91438f04643000⟩,
  ⟨3261299, 0x81b470a1a91a2818c10a1011328e8444302c⟩,
  ⟨3263031, 0x81b420226716385a410a063132891474302c⟩,
  ⟨3263771, 0x83041d606d046889c0562c70a5839c44702c⟩,
  ⟨3264023, 0x81b45ca085031899c58e10b132852c48302c⟩,
  ⟨3265079, 0x899c256101043818c70a2650358e8440702c⟩,
  ⟨3265206, 0x21899c0da0870b58f842d20c90358484703000⟩,
  ⟨3266615, 0x28080040c21010b480ac0d62e10938b0c2cf02c⟩,
  ⟨3266619, 0x10800c1d60e103685a40562c7170872470302c⟩,
  ⟨3266742, 0x28085ac10e04d06484841463451f085a424f000⟩,
  ⟨3267095, 0x301082b425610b014882414e2c1054c0a204d024⟩,
  ⟨3267111, 0x81840da16913380ac2162c7014859c38b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part056Safe : Family 1 12 odd12Part056 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part057 : List Profile := [
  ⟨3267123, 0x840410e26703181b42d22c71918e8424b02c⟩,
  ⟨3267125, 0x290821c092025133848458e10b1c28994393000⟩,
  ⟨3267126, 0x2908404092063043899c70a2090358f04583000⟩,
  ⟨3267222, 0x28082b408e085061842c70a1451f08d14583000⟩,
  ⟨3287515, 0x280800c80608d02684a40ce027015888c34302c⟩,
  ⟨3288295, 0x280918c002061013852c34e165151860c38f024⟩,
  ⟨3288301, 0x280918c10204d003809c50e14b0b28a8c307024⟩,
  ⟨3288379, 0x8a9c80608d094830405a28703385941cb02c⟩,
  ⟨3288427, 0x88a454e403046809405a065015819c503024⟩,
  ⟨3288519, 0x28080140c2229055812c34e069032889438f024⟩,
  ⟨3288523, 0x88a454e403046831c05a02b0718194543024⟩,
  ⟨3288525, 0x280918c10204d003842429628715186143c3024⟩,
  ⟨3288526, 0x28088a4142083026801c15628711281a4487024⟩,
  ⟨3291355, 0x280800c046403013811c0d602b17086943cb02c⟩,
  ⟨3291499, 0x940480608d035831c0ca0e30158c8458302c⟩,
  ⟨3291595, 0x940480608d03281ac18e0e9033839464302c⟩,
  ⟨3291610, 0x280918c11a04b07081ac1862251908a1c3c3000⟩,
  ⟨3295035, 0x83ac54e08d1638e8c4ca02508484842c702c⟩,
  ⟨3298871, 0x1810c64a06d1638e8c4ca085014829c48302c⟩,
  ⟨3298875, 0x10800c1d62c703689942d210b0908d0c1cf02c⟩,
  ⟨3298931, 0x8c9410e101163818c0da2650b48d0c38f02c⟩,
  ⟨3302715, 0x81b411a0c116380b4746287090890c68302c⟩,
  ⟨3302763, 0x8a9c11a2c71d180b404a1090d3850448702c⟩,
  ⟨3305835, 0x940411a3a303281ac18e0e9033839464302c⟩,
  ⟨3305946, 0x231813411a0eb03681ac1860670838a1c687000⟩,
  ⟨3306551, 0x1810c58e02d153821c2422870558a8c68702c⟩,
  ⟨3306555, 0x8b1c1c22a704380b40c63a30748c0450b02c⟩,
  ⟨3306587, 0x1808c0da2c70258e8c05a0650d381a464302c⟩,
  ⟨3306603, 0x808c58e2a71d1819405a0250d381a460302c⟩,
  ⟨3306611, 0x840458e02d153821c0c62090b48d0c54702c⟩,
  ⟨3310519, 0x120184ac11a345013818c0521e1092c0a2059022⟩,
  ⟨3312499, 0x186a480608d09580ac68a047080869424b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part057Safe : Family 1 12 odd12Part057 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part058 : List Profile := [
  ⟨3312535, 0x280800c09a4030138234056345052878424b02c⟩,
  ⟨3313095, 0x10308a9c44e2a50a581a40ca2810d0c0b2051022⟩,
  ⟨3313351, 0x818454e4030d480ac2162a505286843c702c⟩,
  ⟨3316075, 0x940404a023191889c0d61090b38a141cb02c⟩,
  ⟨3316279, 0x184ac64a403080821c08e323035829c58302c⟩,
  ⟨3316827, 0x808c8060630d48a9c0ca06b0748a145c302c⟩,
  ⟨3318199, 0x280801411a04d1138a1c44a129031842438302c⟩,
  ⟨3318235, 0x280800c09a08d113869c252109112838c30302c⟩,
  ⟨3319239, 0x818454e02d0d38a9404e14b11381a43c302c⟩,
  ⟨3319243, 0x21153801c18e2a5032889c44a0e3034c0b2051022⟩,
  ⟨3319245, 0x290828409a08d0168d1450e14b11386143c3000⟩,
  ⟨3319246, 0x290828435204d0468d1450e14b11386043c3000⟩,
  ⟨3322075, 0x900c046325095818c0d60650748c0458702c⟩,
  ⟨3322215, 0x94040c2141104889c0d60651128c8450b02c⟩,
  ⟨3322219, 0x940404a08711381ac6461090a0889450b02c⟩,
  ⟨3322221, 0x28082b40960a1201823468a0e31438b0c2c3000⟩,
  ⟨3322222, 0x28082b414204b04682ac0d61411128a1c643000⟩,
  ⟨3322315, 0x940480608d032831c0d60e90338c841cb02c⟩,
  ⟨3322330, 0x280918c09a08d035830c0ca2251048514603000⟩,
  ⟨3322971, 0x900c0460c109580b42520e90348b0c60302c⟩,
  ⟨3323083, 0x900c0462a7013831c05a2a507481a43c702c⟩,
  ⟨3323275, 0x10118a9c44e28708481ac44a1e1034c0b200d028⟩,
  ⟨3326835, 0x86a40da0631a282140ca16913280a474302c⟩,
  ⟨3330411, 0x940404a32304484240d62270a0859c50b02c⟩,
  ⟨3330522, 0x231940409608d0618c8c0d61450838d0c3c3000⟩,
  ⟨3330615, 0x1810c64a12b0438e8c4ca06b014829c40702c⟩,
  ⟨3330994, 0x280918c09a0c30468b1c2122090a3859c2c7000⟩,
  ⟨3331163, 0x1812c1d612b044838474606b19181a440b02c⟩,
  ⟨3331607, 0x194040423a3132842c0d6029053890440702c⟩,
  ⟨3334459, 0x81b405a08d094818c44e287070889468302c⟩,
  ⟨3334491, 0x81b405a08d031838444e1a70948d0444b02c⟩,
  ⟨3334507, 0x94040460250328b1c44e1a71b0858468702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part058Safe : Family 1 12 odd12Part058 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part059 : List Profile := [
  ⟨3334515, 0x81b411202d08084a40c62270d38d8468702c⟩,
  ⟨3334618, 0x290813411a1a92018a1c1863450a38194383000⟩,
  ⟨3335259, 0x808c18206d0168e8c58e1a7034890c68302c⟩,
  ⟨3335451, 0x83040da02d143823444e1290a5839468302c⟩,
  ⟨3335499, 0x2100381b418e0651d18b1c0d20671a0c0b2051022⟩,
  ⟨3335626, 0x46302683ac0da2870a5842458e181151c002009006⟩,
  ⟨3343287, 0x1090840164030f4899c21602903187842c702c⟩,
  ⟨3344103, 0x30908401626720187a409a10b120850434302c⟩,
  ⟨3344183, 0x210802c0c2043153900c4ce06703488042c702c⟩,
  ⟨3344187, 0x908454e403046899c04a0e1072888424b02c⟩,
  ⟨3344231, 0x210802c54e403046812c4ce0250a0828c44302c⟩,
  ⟨3344238, 0x280918c84204b0468314296241084839438f000⟩,
  ⟨3345211, 0x280802c84208d201811404a0e1122849444702c⟩,
  ⟨3345303, 0x90843d2027046899c5ca06305282a43c302c⟩,
  ⟨3345307, 0x180848421e9133900c216029072870c3c302c⟩,
  ⟨3345309, 0x280918c84204704683240520e50848724443000⟩,
  ⟨3345723, 0x280800c84208d022900c1c22a112285942c702c⟩,
  ⟨3345821, 0x28088a484208d022832404e14b1c28784387000⟩,
  ⟨3345849, 0x280918c11a421026852c1860270f18594387000⟩,
  ⟨3345975, 0x309084016267153811c80610b090890424b02c⟩,
  ⟨3345979, 0x190844ce047153900c10a10b120848454302c⟩,
  ⟨3346077, 0x231811c842267042842c54e0c90a58a04307000⟩,
  ⟨3348023, 0x908454e267201821c2020630928a1440702c⟩,
  ⟨3348027, 0x90844ce023153900c0c610b120849440702c⟩,
  ⟨3348071, 0x30802c0962a7133900c0d60650a0882450b02c⟩,
  ⟨3348083, 0x90844ce2a7043900c216063092898428702c⟩,
  ⟨3348086, 0x280918c096421043818c2960a3142898c2cb000⟩,
  ⟨3348195, 0x29090844ce08720181341920270a1860450b000⟩,
  ⟨3349047, 0x28080840161010318b940d6209142859c5c302c⟩,
  ⟨3349051, 0x94040460c10358b9450a1870b383a458302c⟩,
  ⟨3349147, 0x1808c4ce1e902381ac802027172848c3cb02c⟩,
  ⟨3349559, 0x18c942022a7043811c80602b0358b8450302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part059Safe : Family 1 12 odd12Part059 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part060 : List Profile := [
  ⟨3349563, 0x8c9410e2a7070900c0c606b1708a041d302c⟩,
  ⟨3349689, 0x2318c948420470438a9c1860270a287245c3000⟩,
  ⟨3350967, 0x87a411a02d1c28a1c252109012848444b02c⟩,
  ⟨3351003, 0x180b470a08d0f481142121a709488941c702c⟩,
  ⟨3351863, 0x1810c54e02d201823450e12903386142cb02c⟩,
  ⟨3351867, 0x8a9c80608d016830450e1290b2819c1cb02c⟩,
  ⟨3351911, 0x30802c54e043016900c2823630d3859448702c⟩,
  ⟨3351915, 0x8a9c04640301680942123630d3890c1cb02c⟩,
  ⟨3351917, 0x2188a48422a7046900c05a0c7071890c30b000⟩,
  ⟨3351918, 0x28085ac842045201823418e065033859438f000⟩,
  ⟨3352759, 0x6100587a409a40314384a4146121093c0b205101a⟩,
  ⟨3352891, 0x280800411a2e501284a40ce02b081889444702c⟩,
  ⟨3352983, 0x187a405a08d026842415602b094829444b02c⟩,
  ⟨3352987, 0x1808c05a1e9023900c6c6027015888c48b02c⟩,
  ⟨3352989, 0x23181343d202d046908418610905288943c3000⟩,
  ⟨3353011, 0x46802c3d242108080b408e403031888c48b02c⟩,
  ⟨3353017, 0x231813411a1e90168094802129090809c447000⟩,
  ⟨3353655, 0x30810c0162a70168484806287094859454702c⟩,
  ⟨3353659, 0x808c18202d153900c50e1290b281a454302c⟩,
  ⟨3353879, 0x1808454e02d08482ac2962871b1861448702c⟩,
  ⟨3353883, 0x808c54e02d20184240c6129143849c54302c⟩,
  ⟨3353885, 0x231811c18208d15380b425202b0a5888c543000⟩,
  ⟨3353899, 0x118114016025153900c21202d1b18a1c48702c⟩,
  ⟨3353907, 0x18a9c20204704680b4806129015888c54302c⟩,
  ⟨3353913, 0x231811418208d2108a9c05a14b1218594503000⟩,
  ⟨3353914, 0x280918c08a0c104684a42962870b28a8438f000⟩,
  ⟨3354843, 0x808c80602d0f4809c0c612919083a43cb02c⟩,
  ⟨3355703, 0x10802c54e101016900c50e02509481a460302c⟩,
  ⟨3355707, 0x10802c54e403016838450e02509481a460302c⟩,
  ⟨3355739, 0x10118a9c80606506383a40d6069180c0b2051016⟩,
  ⟨3355751, 0x5818454e02d0a0900c0960651b1869c2cb02c⟩,
  ⟨3355755, 0x10802c54e40303280b418e1411b183a460302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part060Safe : Family 1 12 odd12Part060 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part061 : List Profile := [
  ⟨3355757, 0x280810c2d6087210831c2960ab0b08c84607000⟩,
  ⟨3355758, 0x28085ac096087210900c18e0e30518c840d3000⟩,
  ⟨3355763, 0x10802c54e101016900c04a1a70948c040d302c⟩,
  ⟨3355766, 0x28085ac0960872108e142960c705185940d3000⟩,
  ⟨3356727, 0x28080840161010318b9450e06b170859c24f02c⟩,
  ⟨3356731, 0x280808c0160c10238b940d602b1428b842cf02c⟩,
  ⟨3356827, 0x808c05a40301387a40c61291438c8424f02c⟩,
  ⟨3356851, 0x10800c05a1e9201809c2422090948c843cb02c⟩,
  ⟨3356857, 0x29080b409a08706190848060270a28c0424f000⟩,
  ⟨3359547, 0x181b411a0eb0248e1458e265090840c68702c⟩,
  ⟨3359603, 0x182340da2671c28b1c096401090840c44302c⟩,
  ⟨3360059, 0x83ac11a2a716390042d2063033840c2cb02c⟩,
  ⟨3360107, 0x210802c1d608d153811404a169081819c68702c⟩,
  ⟨3360311, 0x1810c0da267163821470a2650a581a448302c⟩,
  ⟨3360315, 0x75808c0da0490038b1c2160631328e1468702c⟩,
  ⟨3360371, 0x10800c4ce06d0328b1c2d22650a581a438f02c⟩,
  ⟨3360539, 0x1081b48420eb003818c70a10b130819c68702c⟩,
  ⟨3360555, 0x1183ac00e2a70128b1c0923a313284240d302c⟩,
  ⟨3360563, 0x280918c11a0490318b1c802029084880438b000⟩,
  ⟨3360569, 0x23182348420eb153812418a14b072842438b000⟩,
  ⟨3360570, 0x29082348420eb024831470a14b084839438b000⟩,
  ⟨3360611, 0x280823484216b025831470a14b0848584483000⟩,
  ⟨3360618, 0x290823484204b07583142961090b4839438f000⟩,
  ⟨3363383, 0x10802c0da267080818c70a265035859c50b02c⟩,
  ⟨3363387, 0x10800c0da0eb0708e8c0d62650c38a144c702c⟩,
  ⟨3363431, 0x30802c08642113381b470a141142859c38b02c⟩,
  ⟨3363443, 0x899c0da08503181947462c7014899450b02c⟩,
  ⟨3363446, 0x290821c4ce421025818c806143051898c50b000⟩,
  ⟨3367227, 0x36802405a08d060811470a2870338b1c68702c⟩,
  ⟨3367259, 0x81b405a08d1c2818c34e109094819c44b02c⟩,
  ⟨3367275, 0x36802c84202d04681140ca385063819c68702c⟩,
  ⟨3367283, 0x181b411a02d2108e140920650338d0c30b02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part061Safe : Family 1 12 odd12Part061 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part062 : List Profile := [
  ⟨3367386, 0x28088a411a04b0708e1418e4011638704247000⟩,
  ⟨3367991, 0x30810c01202d036848458e2871c28d0c54702c⟩,
  ⟨3367995, 0x10802c18206d21080b42d214b034890c68302c⟩,
  ⟨3368027, 0x808c0da0c10168b1c70a1a70348d0c48702c⟩,
  ⟨3368043, 0x10802c8420650168a9c746141063859454702c⟩,
  ⟨3368051, 0x10802c05a2a721081940c614b0b4859454702c⟩,
  ⟨3368219, 0x81b418202d1438234746129033839468302c⟩,
  ⟨3368235, 0x10908401602515380b42121690a5890c0d302c⟩,
  ⟨3368243, 0x1685ac092101210823454e063201890c2cb000⟩,
  ⟨3368249, 0x280918c09208d06284848022c7084890c38f000⟩,
  ⟨3368250, 0x28081242d608d210818c70a14b0818594487000⟩,
  ⟨3368267, 0x81b404602d063842470a4011b1839448702c⟩,
  ⟨3368291, 0xb580b484208d153812c0ca141063900c2cb000⟩,
  ⟨3368297, 0x280918c11a049062842458e141200890c38f000⟩,
  ⟨3368298, 0x28081142d6421046831c2063850a5890c2cb000⟩,
  ⟨3371063, 0x10802c20206d016818c70a2870948c0c68702c⟩,
  ⟨3371067, 0x10802c0da02d070818c70a2870948c0c68702c⟩,
  ⟨3371099, 0x1080240da02d031838458e3850d38d0c60702c⟩,
  ⟨3371111, 0x81840da1410168b1c0ca3850d38d0c60702c⟩,
  ⟨3371115, 0x10802c0da02d032850470a0c71b1900460302c⟩,
  ⟨3371117, 0x280918c0960870a08b1c1460c71048d0c6c3000⟩,
  ⟨3371118, 0xb5812c0da141192821c8420a3201831c683000⟩,
  ⟨3371123, 0x10802c0da101016818c70a4010948c0450b02c⟩,
  ⟨3371126, 0xb581b409632504385048420a3201831c683000⟩,
  ⟨3371226, 0x231820c09a06d1928b1c0ca0c90c08d0c50f000⟩,
  ⟨3375543, 0x280802c11a04d1a28f840c62270f0828c14b02c⟩,
  ⟨3375579, 0x184ac35208d1c28d1408a3e103286840cf02c⟩,
  ⟨3375799, 0x590840862670f4821470a0250528f0424702c⟩,
  ⟨3375847, 0x81848421e91c286a40ca0a51e0829c34302c⟩,
  ⟨3375927, 0x10802c84212b1c2899c0c61011008f0424b02c⟩,
  ⟨3375975, 0x28081840163850258f8468a141085858c40302c⟩,
  ⟨3375987, 0x84ac11a1a91c2818c7c234508188040cf02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part062Safe : Family 1 12 odd12Part062 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part063 : List Profile := [
  ⟨3376023, 0x9084256027133821470a0631e087840cf02c⟩,
  ⟨3376039, 0x2808184016421021889c0523c105387842c702c⟩,
  ⟨3376051, 0x28085ac09a421046900c04a121084888424b000⟩,
  ⟨3376053, 0x28081342d608d2108094806121084888424b000⟩,
  ⟨3376054, 0x28081342d6421046900c1860a5100842424b000⟩,
  ⟨3376541, 0x280823409a421114809c8060c90528704307000⟩,
  ⟨3376583, 0x8184352421153900c14a10903486843c702c⟩,
  ⟨3376587, 0x28080848422290038e140ca0c91e083941c7014⟩,
  ⟨3376589, 0x290828435242102682348060a50c088143c7000⟩,
  ⟨3376590, 0xd4828484222902682348061e9052860c383000⟩,
  ⟨3376839, 0x81848421a90f4900c2161430e3890414f02c⟩,
  ⟨3376919, 0x908454e085031842c4ce2270a5898440302c⟩,
  ⟨3376967, 0x94040c22271f0819438e1430348a944c302c⟩,
  ⟨3377335, 0x2808084016345172828c14a0c91f0849c24702c⟩,
  ⟨3377467, 0x28080840160251a2889c1c202b1228f042c702c⟩,
  ⟨3377559, 0x280800404e08d1a28b940560a5064878415302c⟩,
  ⟨3377587, 0x28085ac11a0470808d1480602b0648914387000⟩,
  ⟨3377719, 0x10802c25642113384040c6403093891424b02c⟩,
  ⟨3377815, 0x1808484226701387a414a2e5093848c15302c⟩,
  ⟨3377943, 0x301084ac21602b014900c68a201092c0b2051016⟩,
  ⟨3377971, 0x28085ac08e421046818c70a1470848884393000⟩,
  ⟨3378055, 0x940411a02701583245ca345052878415302c⟩,
  ⟨3378067, 0x290908404e08d023899c806029064848c387000⟩,
  ⟨3378069, 0x26823484202706182b44ce1e92018294383000⟩,
  ⟨3378070, 0x42102682b44ce10b0f4830c8060a50e0c002009016⟩,
  ⟨3378455, 0x280800c15a04704680ac2120672018a0438f024⟩,
  ⟨3378459, 0x2808004182421046889c1ca14b122881438702c⟩,
  ⟨3378461, 0x280811c18208d21088a428e0e52018914387000⟩,
  ⟨3378567, 0x940411a02701583245ca2a5052878415302c⟩,
  ⟨3378581, 0x280823409a0c321082b404e4030a3870c40b000⟩,
  ⟨3378711, 0x280800c08e10b042900c0560291528a8448302c⟩,
  ⟨3378823, 0x280808400a42108583245ca205130860c15302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part063Safe : Family 1 12 odd12Part063 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part064 : List Profile := [
  ⟨3378837, 0x23821415a421133830c04e1e91c28294783000⟩,
  ⟨3379419, 0x180843521e91a28e140ca3e107186043cb02c⟩,
  ⟨3379767, 0x2184ac016267210821c04a385090849478302c⟩,
  ⟨3379891, 0x290821c09a3252018d14186027104851424b000⟩,
  ⟨3380315, 0x1812c352023095819470a06b0348f8440b02c⟩,
  ⟨3380427, 0x808c3520c9201819454e2a507486043cb02c⟩,
  ⟨3380441, 0x231940411204d070832468a1832008a14343000⟩,
  ⟨3380759, 0x19404042403210842c052203092890414f02c⟩,
  ⟨3381303, 0x184ac202325043811c68a2e50158b0415302c⟩,
  ⟨3381307, 0x11802c2560c1192811c0d64030158b8448b02c⟩,
  ⟨3381427, 0x280918c10e04d1a2809c192145015872424f000⟩,
  ⟨3381783, 0x1808415a12b085900c0d60291048b0414f028⟩,
  ⟨3381799, 0x280810c01602504381ac80602b0148a145c302c⟩,
  ⟨3381811, 0x290840410e047133818c0d64031428b04647000⟩,
  ⟨3381813, 0x280810c10e16b012848468a4031428494647000⟩,
  ⟨3381814, 0x290811c202063043899c70a06b2008a14583000⟩,
  ⟨3381907, 0x29082144ce421013900c09a145064848c24f000⟩,
  ⟨3382295, 0x1808415a12b192852c05606b1728a8440b008⟩,
  ⟨3382299, 0x808c18212b192900c05606b150881448b02c⟩,
  ⟨3382301, 0x1182b418204719284ac68a02b2018b0438f000⟩,
  ⟨3383479, 0x3080b401604d0f482ac2023451438f0424702c⟩,
  ⟨3383515, 0x822405a385095830468a0e31f0848c60702c⟩,
  ⟨3383527, 0x87a470a34504480b4282025032869c78302c⟩,
  ⟨3383533, 0x28082b409a0891a282ac1921410518f0450f000⟩,
  ⟨3383607, 0x84ac05a38504680942523e108486140cf02c⟩,
  ⟨3383611, 0x80b425638504680942523e1084819c1cb02c⟩,
  ⟨3383643, 0x80b4256385044818c2121290718f8460702c⟩,
  ⟨3383655, 0x280800404a3850468d140ca0670d3858444b02c⟩,
  ⟨3383659, 0x940404a385032823468a1a70b0819c44b02c⟩,
  ⟨3383661, 0x28082b40964211c2823418e0e3084858444b000⟩,
  ⟨3383662, 0x28088a4842385025823418e0e3032858444b000⟩,
  ⟨3383667, 0x48e1405a02509582240961091b18f8424302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part064Safe : Family 1 12 odd12Part064 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part065 : List Profile := [
  ⟨3383703, 0x10801405a0271c287a40c63451438f043c302c⟩,
  ⟨3383707, 0x180b411a38507081143d22871a2878444b02c⟩,
  ⟨3383709, 0x2680b415a08d0f483841560c31a28a1c44b000⟩,
  ⟨3383719, 0x818405a1e91c28d8c7c21090c282943c302c⟩,
  ⟨3383725, 0x280813445208d21082848061470f086142c7000⟩,
  ⟨3383731, 0x231813405a08d08080943d2345143848c44b000⟩,
  ⟨3383733, 0x26823405a0ad01287a468a4030908a1c04f000⟩,
  ⟨3383734, 0x28081342d608d0618d1480210311382943c3000⟩,
  ⟨3383737, 0x231813405a08d01287a4202345143848c44b000⟩,
  ⟨3383751, 0x2808405a3850f4842418e3631f086143c302c⟩,
  ⟨3383755, 0x808c05a38506387a42123631f087841cb02c⟩,
  ⟨3383757, 0x23181341421a904687a468a40105286043c3000⟩,
  ⟨3383758, 0x23181343520651a282343d20c720086041c7000⟩,
  ⟨3383763, 0x290813435208d21084248060c70a38704247000⟩,
  ⟨3383769, 0x231813405a08d0f4831c68a0e30139004247000⟩,
  ⟨3383770, 0x231813435208d1a287a418e0e30329004303000⟩,
  ⟨3384411, 0x822418202d0958e141c62a51f081a448702c⟩,
  ⟨3384599, 0x80b454e063055823421228709488940cf02c⟩,
  ⟨3384603, 0x84ac05a0e121082340c6385102889448702c⟩,
  ⟨3384605, 0x22830405a0ad09582348423850a3889440b000⟩,
  ⟨3384647, 0x818454e02d055819434e2a5034819c44b02c⟩,
  ⟨3384651, 0x8a9c05a023063819444e3e11b188141cb02c⟩,
  ⟨3384653, 0x29081143520c721082342120e3201871c487000⟩,
  ⟨3384654, 0x2908114352421063819411a14b0e3889c40b000⟩,
  ⟨3387447, 0x30810c01612b01684841563e10948c8460702c⟩,
  ⟨3387451, 0x10802c05a12b070818c70a1290748c0478302c⟩,
  ⟨3387483, 0x822405a06307084ac70a1290748c0478302c⟩,
  ⟨3387495, 0x280810c016141055821c18e06b1f08c8460702c⟩,
  ⟨3387499, 0x28080840160650128e1428206b1808f8450b02c⟩,
  ⟨3387501, 0x290812c1420891928d1470a161071859c50f000⟩,
  ⟨3387502, 0x290812c28232504482ac18e0a32108c842cf000⟩,
  ⟨3387507, 0x290812c05a089012900c2820651b18c8450f000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part065Safe : Family 1 12 odd12Part065 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part066 : List Profile := [
  ⟨3387510, 0x290812c1123250a0900c1460c710484a4643000⟩,
  ⟨3387547, 0x808c05a1e9201809c0c61290748c843cb02c⟩,
  ⟨3387571, 0x23180b409a087012809c2561212008d8c603000⟩,
  ⟨3387577, 0x23180b409a08701284ac2420271b19004603000⟩,
  ⟨3387595, 0x808c3520650f48e1468a0c70c083a478302c⟩,
  ⟨3387603, 0x290822409a4030328c9468a0c90a28824303000⟩,
  ⟨3387609, 0x23182240960c30708c9425212b0d09004643000⟩,
  ⟨3387610, 0x231940411204d0708d141921a1091900450b000⟩,
  ⟨3387619, 0x290813404a089032900c64a4210a28604603000⟩,
  ⟨3387625, 0x290813410e403012809c64a4210c08514603000⟩,
  ⟨3388439, 0x94040c20ad055852c0d628716181a4603008⟩,
  ⟨3388443, 0x808c18212b016900c2520e916181a460302c⟩,
  ⟨3388445, 0x521011830405a0ab1a28b0c50e2431e0c00a00100c⟩,
  ⟨3388487, 0x822405a2a703282ac2960c721081a460302c⟩,
  ⟨3388491, 0x82240ca0c7153900c05a0e321081a460302c⟩,
  ⟨3388493, 0x50801c15a04b0448a9c64a0ab0a58d1450f00c⟩,
  ⟨3388494, 0x280918c096089032831c29606b0348824643000⟩,
  ⟨3388499, 0x23182240c602d025852c0ca2a7210881450b000⟩,
  ⟨3388502, 0x280918c11204b031852c0ca2091a2871c50b000⟩,
  ⟨3388505, 0x231802411204b07080b418e2a71b1900440b00c⟩,
  ⟨3388506, 0x231940411204b03181941c6345200871c50b000⟩,
  ⟨3388508, 0x280918c0120c1044812c296345104871c50b00c⟩,
  ⟨3419367, 0x2910c5ce3650458134156027063878c2c3024⟩,
  ⟨3419373, 0x2808b9c09a08b00382ac0560c7082852c543024⟩,
  ⟨3419591, 0x910c5ce36504582ac04e0c70338694303024⟩,
  ⟨3421607, 0x910c0c2365055809c0d606919082943c702c⟩,
  ⟨3422391, 0x81846ca02d055840425202b1908b043cb02c⟩,
  ⟨3426107, 0x290800411a0eb06085a44ca14b0b283941cf024⟩,
  ⟨3427895, 0x30108b1c0da02b014842c5c6241092c0b2051026⟩,
  ⟨3427899, 0x10800c1d62c703685a405610b17180a424b02c⟩,
  ⟨3429943, 0x1910c04206d0b48b1c216167014829c24b02c⟩,
  ⟨3429947, 0x94042d2087031842c4ca06b0a5898c2cb02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part066Safe : Family 1 12 odd12Part066 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part067 : List Profile := [
  ⟨3430874, 0x52102683ac186067035841c5c62090f2c00204d004⟩,
  ⟨3430967, 0x1910c0421690368b1c05210b0b3829c24b02c⟩,
  ⟨3430971, 0x180841d616916381b405610b01487245c302c⟩,
  ⟨3431030, 0x2808b9c2d20630438b1c08e1491328b8c147000⟩,
  ⟨3431126, 0x521221830c08e2c7085851434a1c9170c00204d004⟩,
  ⟨3431322, 0x52102683ac1862c7085819c392209141c00204d004⟩,
  ⟨3431479, 0x280800c5ce08708085a405606b0238a845c701c⟩,
  ⟨3431483, 0x910c10e0c10b48b1c0da14b07381a45c302c⟩,
  ⟨3435347, 0x521221811c18e067094842c30a3410e4c00204d004⟩,
  ⟨3435575, 0x30802408602d16385a405606d0a58d0454702c⟩,
  ⟨3435579, 0x808c18202d0b481b40561291508b8c6c302c⟩,
  ⟨3436055, 0x180846ca0ab0168b1c05210b143829c48702c⟩,
  ⟨3436059, 0x2100181b405612908580a458a283092c0b204d028⟩,
  ⟨3436061, 0xc117382ac6ca02b09480b4292283150c002005004⟩,
  ⟨3436077, 0x290808c14204916380ac15602d1218b8c6c3000⟩,
  ⟨3436085, 0x280810c5ce08509480ac18a1690a48b8c543000⟩,
  ⟨3436089, 0x28083045ce04704284a42d21211328b14683000⟩,
  ⟨3437270, 0x290910c09a08b08582ac186129162851438b000⟩,
  ⟨3437623, 0x30810c6ca00901685a458e1211048a8c64302c⟩,
  ⟨3437627, 0x808c6ca0c10b48b1c05a0690748c8448702c⟩,
  ⟨3438103, 0x180846ca0ab016842c25202905389944c302c⟩,
  ⟨3438107, 0x2106081b40122870348b140d6029180c0b204d028⟩,
  ⟨3438109, 0x52106082ac05a14b094829c4c22651b0c00a001004⟩,
  ⟨3438125, 0x290910c1420490438b1c2960ab0538a8c1cf000⟩,
  ⟨3438133, 0x290810c05a0870628b1c2d214b05389946c3000⟩,
  ⟨3438137, 0x52122185a418a12108584a458a3410e2c002005004⟩,
  ⟨3438222, 0x290828409a0eb055822c29606b03489944c3000⟩,
  ⟨3441591, 0x8f8c15a12b113823468a02703180a4383020⟩,
  ⟨3443571, 0x29086a468a227023818c11a3830808724443000⟩,
  ⟨3443607, 0x1f180140c2027095889c09a345054848c24f02c⟩,
  ⟨3444167, 0x94040c22271c18a9404e0a503482a43c302c⟩,
  ⟨3444423, 0x1280818421614b1c1829c3421e3130c0b204d024⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part067Safe : Family 1 12 odd12Part067 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part068 : List Profile := [
  ⟨3449271, 0x21823401212b1138d1405a383012889424302c⟩,
  ⟨3449751, 0x18d9409a0ab04680b468a027143819c24702c⟩,
  ⟨3449781, 0x2682346ca0ad113809468a02d0138a1c243000⟩,
  ⟨3450311, 0x280846ca02d0638a9444e38301381a43c302c⟩,
  ⟨3450567, 0x1080146ca0ab0168a9418e0271c18a8c30702c⟩,
  ⟨3450647, 0x180846ca0ab016842c7062a50c2819c44302c⟩,
  ⟨3450695, 0x81846ca02d113842c54a3830a1861444302c⟩,
  ⟨3451063, 0x8b9c11612b05580b42021291c1818c58b018⟩,
  ⟨3451111, 0x81845ce3650558d14282027016869c34b018⟩,
  ⟨3451251, 0x290811c11a4431138d1418e141081869458b000⟩,
  ⟨3451287, 0x18d9444e0270468d1405a0471c1829424702c⟩,
  ⟨3451315, 0x290813488608d11384a404a1210818b14447000⟩,
  ⟨3451335, 0x280846ca2271a2831c056027016881c34b02c⟩,
  ⟨3451347, 0x501173813444e345061809c3922870f0c00200900a⟩,
  ⟨3451995, 0x1011830425638309481a4392205150c0b204d028⟩,
  ⟨3452103, 0x280846ca0ab15280b418e0270158a8c34b02c⟩,
  ⟨3452183, 0x940415a0630558e0c11a2a503382a4503008⟩,
  ⟨3452231, 0x8d9415602d15282240ca0c71c1819c0d302c⟩,
  ⟨3452295, 0x81846ca02d0138e0c54a22705281a43c302c⟩,
  ⟨3452355, 0x290813411a0c70a580b468a22701380ac3c3000⟩,
  ⟨3452357, 0x290813411a0c71a2889c05a14b01380ac3c3000⟩,
  ⟨3452358, 0x290813488608d1a2831c44e14b0828614383000⟩,
  ⟨3457907, 0x290910c11234502480940ca2271d085242c3000⟩,
  ⟨3459419, 0x1808444e06d16383ac1c202b0e48e0444702c⟩,
  ⟨3459639, 0x1808415a2c703685a4052265085829c153028⟩,
  ⟨3459687, 0x81840da1690d48d1428226508582a434b02c⟩,
  ⟨3459699, 0x290910c1121690318d1408e1050a48e8438b000⟩,
  ⟨3459702, 0x290910c112169023818c68a1490828e8438b000⟩,
  ⟨3459798, 0x44305681342560c3163842c2862e30e2c00204d004⟩,
  ⟨3459923, 0x290818c886047163889c11a1050a48724507000⟩,
  ⟨3460379, 0x6083ac00e045036889c11a2c71c1852c44702c⟩,
  ⟨3460631, 0x301081b458e14b0858e0c4820a7092c0b204d028⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part068Safe : Family 1 12 odd12Part068 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part069 : List Profile := [
  ⟨3465587, 0x290910c11a02511381242521030a08d0458b000⟩,
  ⟨3465942, 0x56910c6ca04d055822c18610b0528b1c38b000⟩,
  ⟨3466067, 0x29080840c602d1a2889c216149143880458b000⟩,
  ⟨3466097, 0x290910c04a08d024889c2521410818d0458b000⟩,
  ⟨3466775, 0x1808415602d0958b1c29610b1c1829c48702c⟩,
  ⟨3467027, 0x29080840c602d1a2842c44e1491438b14403000⟩,
  ⟨3467319, 0x94040c20ad0808b1c15602b0548d84507018⟩,
  ⟨3467323, 0x808c1822e701681b42d21290158b14683018⟩,
  ⟨3467355, 0x2100180b41c206d01584a458a2831b0c0b204d018⟩,
  ⟨3467367, 0x818415a1411b282ac352345051869c6c3018⟩,
  ⟨3467371, 0x94045ce08901285a468a0650a08e0c393018⟩,
  ⟨3467373, 0x50117382241561411a2841418e3830e4c002005018⟩,
  ⟨3467374, 0x50117385041120ab1a2831c20a3830e4c002005018⟩,
  ⟨3467379, 0x109404202009173809468a1690b08b14707018⟩,
  ⟨3467382, 0x30910c0122e70238d942822c70b4828c683018⟩,
  ⟨3467446, 0x290818488600902682ac2420a31638e84507018⟩,
  ⟨3467478, 0x30910c5ce04d00482ac6ca1070528d14303018⟩,
  ⟨3467494, 0x281848862e7036813458e16908286045c7018⟩,
  ⟨3467603, 0x5010238b9c44e1051a2831c30a3830e4c00200900a⟩,
  ⟨3467730, 0x4430268b9c44e06d063841c68a1c9091c00200900a⟩,
  ⟨3468311, 0x818415a02d09582ac0562c70a58d04547008⟩,
  ⟨3468315, 0x101183040da02b0948a841ce2831d0c0b204d028⟩,
  ⟨3468317, 0xc105682ac25602b016852c68a2a11c0c002005004⟩,
  ⟨3468563, 0x290802408e063016889c11a14b1c18d14503008⟩,
  ⟨3474359, 0x10b581843d2385133842c3c21210b1c092045020⟩,
  ⟨3475175, 0x910c0c216b0f48e1421614b120868414f024⟩,
  ⟨3475255, 0x290910c04200b1c2852c04a10b053888424b024⟩,
  ⟨3475259, 0x29080048863850468304296165072888424b024⟩,
  ⟨3475303, 0x122185ac70a08d012819c1460a7110c0aa049020⟩,
  ⟨3475310, 0x52122182040163850a5842c4821650b0c00a049018⟩,
  ⟨3476283, 0x28080042d60c117282340561c9033888c403024⟩,
  ⟨3476375, 0x28b9c0c20270f4899c5ca04701582a4443024⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part069Safe : Family 1 12 odd12Part069 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part070 : List Profile := [
  ⟨3476379, 0x910c5ce0230f483045ca1c9072888c3c3024⟩,
  ⟨3476381, 0x2908014886047013823470a0c90e4888430f024⟩,
  ⟨3476795, 0x501060823400e047015852c48a223150c0b204d024⟩,
  ⟨3476893, 0x22182045ce00702387a470a14b013888c307024⟩,
  ⟨3476921, 0x290910c04600b022830470a1c9111878c40f024⟩,
  ⟨3477047, 0x280800c04216b17280ac29610b12084942cb024⟩,
  ⟨3477051, 0x280808400616b17280ac29610b12084942cb024⟩,
  ⟨3477149, 0x290910c1020470038e1429610b140861c3c7024⟩,
  ⟨3478199, 0x1087a40162671c288240d6167080818c3cb02c⟩,
  ⟨3479095, 0x28080042d60611c2842c296209120849414f024⟩,
  ⟨3479099, 0x280808400616b1c2842c2960e90c3890424b024⟩,
  ⟨3479158, 0x290910c0860610058e140d614b12081a42cb018⟩,
  ⟨3479197, 0x52122183041163850a5880c3061e5092c002005024⟩,
  ⟨3479207, 0x30810c3d200b0358e144ce2090a5860c3cb02c⟩,
  ⟨3479221, 0x290910c08600b1c2821c18614b09287942cb024⟩,
  ⟨3479270, 0x280810c2d6385064822c0d614b10481a4483000⟩,
  ⟨3479735, 0x221802c3d208b17281ac202047031859c3cb02c⟩,
  ⟨3480119, 0x28080040c216b17281ac216121104859c5c3014⟩,
  ⟨3480123, 0x280800c2d6023035811c5ca02b085859c5c3014⟩,
  ⟨3480215, 0x28080045ce0270458b944120a506482a4247024⟩,
  ⟨3480219, 0x910c5ce0c10f4822c5ca1c90a2848c407024⟩,
  ⟨3480221, 0x29080148860470458e1404e0c90e4848c3cb024⟩,
  ⟨3480631, 0x280800c0862e504381ac2962091708a040d302c⟩,
  ⟨3480635, 0x280800410e0c117281ac05614b1708a0424f02c⟩,
  ⟨3480733, 0x29082048860070238e1404e14b0c18b843cb024⟩,
  ⟨3480743, 0x910c5ca08b0f481ac296025013860c3cb02c⟩,
  ⟨3480749, 0x21910c5ce00b0458e143d20c50a2860c393024⟩,
  ⟨3480757, 0x280802c1162e71c2811c14602b06485142cf024⟩,
  ⟨3480761, 0x290910c0160470438e142020c30e487945c3024⟩,
  ⟨3482039, 0x218e141160090f480b46c6287012848444b02c⟩,
  ⟨3482519, 0x8d9470a02d0138a1c6c608b031819c3c302c⟩,
  ⟨3482549, 0x2685ac6ca08d13382ac1922870948484207000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part070Safe : Family 1 12 odd12Part070 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part071 : List Profile := [
  ⟨3482935, 0x1810c6ca3850168a1c11a1290b2819c30b02c⟩,
  ⟨3482983, 0x30810c0163651c280b46c61410d3859448702c⟩,
  ⟨3483415, 0x180846ca0ab1338a1c216029094861424b02c⟩,
  ⟨3483445, 0x280810c2d608d1c28314296129143861c24b000⟩,
  ⟨3483463, 0x81846ca02d1c28d8c0ca1a7053819c34702c⟩,
  ⟨3483493, 0x290810c88600b1c28d8c18a14b121861c2c7004⟩,
  ⟨3483831, 0x822c3d202d08082ac50e3630318b1448b02c⟩,
  ⟨3484055, 0x8d9411602701682ac056363052832448b02c⟩,
  ⟨3484083, 0x28084042d638502382342520c9015888c393000⟩,
  ⟨3484439, 0x180846ca26705584a450e10b014861424b02c⟩,
  ⟨3484727, 0x30810c6ca0090168b9450e1211b1859454302c⟩,
  ⟨3484731, 0x808c6ca0c10168b9450e1290b28a840d302c⟩,
  ⟨3484951, 0x290800c05a04717280ac25214b046888c543008⟩,
  ⟨3484979, 0x2218d942d6385023818c25208d081819c447000⟩,
  ⟨3485207, 0x180846ca0ab01684a450e029085829c54302c⟩,
  ⟨3485211, 0x808c18236517280b42522870c38a8424f02c⟩,
  ⟨3485213, 0x290910c08e0c104284a470a14b0c38a04607000⟩,
  ⟨3485229, 0x21808c2d636501683146c6385143861c487000⟩,
  ⟨3485237, 0x290810c8860851c2831425214b0c38a04607000⟩,
  ⟨3485241, 0x290910c1820470428e142521870a58a04607000⟩,
  ⟨3485879, 0x80b470a1e904584044120630948b143cb02c⟩,
  ⟨3486359, 0x1080146ca0ab016842c252063143898c60302c⟩,
  ⟨3486363, 0x8d9404602d1c284a40c60e9013879460302c⟩,
  ⟨3486365, 0x290813405a0ab094830c1160e11628a1c607000⟩,
  ⟨3486389, 0x280810c2d60c30458d8c70a2090b3851424b000⟩,
  ⟨3486422, 0x290910c09a06504582ac0d62c50618514607000⟩,
  ⟨3486775, 0x10802c6ca385016840450e063094859454702c⟩,
  ⟨3486779, 0x108d94016385016838450e12901281a460302c⟩,
  ⟨3486830, 0x2185ac88636504385041560c70358c84607000⟩,
  ⟨3486838, 0x2185ac886365055821c0d60c70a08c84607000⟩,
  ⟨3487255, 0x18084886365055842c0d6029130829c48702c⟩,
  ⟨3487259, 0x8d940460631c280b41d2129085898460302c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part071Safe : Family 1 12 odd12Part071 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part072 : List Profile := [
  ⟨3487261, 0x52106080b42523850a5882430e261181c00a001004⟩,
  ⟨3487277, 0x21808c2d63650168d8c70a287062861c487000⟩,
  ⟨3487285, 0x2185ac6ca02d0438e1418a3630908a1c603000⟩,
  ⟨3487289, 0x16b1b280b470a0c509084a4216287180c00a001004⟩,
  ⟨3487318, 0x29081048863850a581ac2160c70c3880c487000⟩,
  ⟨3487348, 0x21910c6ca16b043831c6c60ab0a08494643000⟩,
  ⟨3487799, 0x10802c202365016818c5ca2870948b8424f02c⟩,
  ⟨3487803, 0x108d9401602d0708b940c62870948b8424f02c⟩,
  ⟨3487895, 0x8d9404e02d0458b940c6129052882460702c⟩,
  ⟨3487899, 0x8d9405a0c10458b942521450158b0424f02c⟩,
  ⟨3487901, 0x168b9c08e08b06183842523850f48b1450f000⟩,
  ⟨3487911, 0x8d9405602d055822c6c6027052832448b02c⟩,
  ⟨3487917, 0xb5813414202d04580ac6c60ab0f485142cf000⟩,
  ⟨3487923, 0x221822c5ce0471c2809c3d20c30a284a4393000⟩,
  ⟨3487925, 0x21822c05a2e71c287a404a02b094851458b000⟩,
  ⟨3487926, 0x22185ac08e101045830c70a1e909487243cb000⟩,
  ⟨3487929, 0x16830408e08b1738e143d2129015851458b000⟩,
  ⟨3488279, 0x81846ca28709480b415610b014829c58302c⟩,
  ⟨3488283, 0x808c6ca06301684a45ca287085880c5c302c⟩,
  ⟨3488285, 0x290808c18204701684a450e385162861c607000⟩,
  ⟨3488301, 0x290810c04602d1b1809450e3850b3861c583000⟩,
  ⟨3488309, 0x290810c10e0250168a1c2423631c28b14603000⟩,
  ⟨3488313, 0x290830408e0871338a1c70a1211b18724583000⟩,
  ⟨3506615, 0x1f1802c0c212b1a2813444e3c105184843c302c⟩,
  ⟨3506651, 0x184ac68a1a9011811444e3831e0819434302c⟩,
  ⟨3506871, 0x108f8c01612b1c2809468a3c1080848c24b02c⟩,
  ⟨3506919, 0x1087a47c600b1c2809468a3c103282942c302c⟩,
  ⟨3506999, 0x58f8c08612b1138d140c60851e0880405302c⟩,
  ⟨3507047, 0x28080840162270128d147063c1051850444302c⟩,
  ⟨3507059, 0x1094042d63451c280947c210b110850424b000⟩,
  ⟨3507095, 0x28f8c04e12b026821468a2270318f043c302c⟩,
  ⟨3507111, 0x28080840160ad012889c782383051829c14b024⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part072Safe : Family 1 12 odd12Part072 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part073 : List Profile := [
  ⟨3507123, 0x28085ac09a08d1a28f8404a2270818484443000⟩,
  ⟨3507125, 0x280813415a08d0128f8468a22701384842c7000⟩,
  ⟨3507126, 0x28085ac09a08d1f08d1444e0c30818294403000⟩,
  ⟨3507613, 0x280813415a08d0608d147c22270528394383000⟩,
  ⟨3507655, 0x81843523850f48f8454a06505281a434302c⟩,
  ⟨3507659, 0x290808400e1a91c283240ca3451f0838c0d3014⟩,
  ⟨3507661, 0x280828415a04d0468d147c22270528394383000⟩,
  ⟨3507662, 0x5082b408a1a91c287a468a08d1f08294383000⟩,
  ⟨3507911, 0x81843d23850d48f842162a50d0829430702c⟩,
  ⟨3507991, 0x940410a385031842c7c22a513088040cf02c⟩,
  ⟨3508039, 0x1280818444e10b1c1852c4c20a7100c0b204900e⟩,
  ⟨3508407, 0x108f8c01612b1a284045ca0c9054848c24f02c⟩,
  ⟨3508539, 0x58f8c0460c10958d1408a227122872424f02c⟩,
  ⟨3508631, 0x8f8c04e3450f48b9411a06305282a43c302c⟩,
  ⟨3508659, 0x28085ac202345046811c1863e11138914387000⟩,
  ⟨3508791, 0x10802c2560ad0808d145ca0631f0849424f028⟩,
  ⟨3508887, 0x280847c612b0138d145ca0c9054849c24702c⟩,
  ⟨3509015, 0x1095818c44e345042842c7c2029100c0b2051016⟩,
  ⟨3509043, 0x28085ac08e0631a2823444e3e10818524443000⟩,
  ⟨3509127, 0x94040c202711380ac68a0a9052881c48b02c⟩,
  ⟨3509139, 0x290910c04e0470618d1411a3850a38724443000⟩,
  ⟨3509141, 0x290910c04e047046832468a3850528724247000⟩,
  ⟨3509142, 0x521221811c1863450858e1428e1c9110c002009016⟩,
  ⟨3509527, 0x280800c15a047172823454a02b0a58a84387008⟩,
  ⟨3509531, 0x608f8c00e12b023823444e2a50a5839448b02c⟩,
  ⟨3509533, 0x28082b41820470468d1470a1470728f84387000⟩,
  ⟨3509639, 0x81847c60270f48b9454a0a50c1870478302c⟩,
  ⟨3509653, 0x290910c08e0c3013823468a14b113870c48b000⟩,
  ⟨3509783, 0x1940408e085172842c2962a50158a8448302c⟩,
  ⟨3509895, 0x81847c61e90138b9454a0a9052881c30702c⟩,
  ⟨3509909, 0x23910c10a0ad061809c3d23851a28294783000⟩,
  ⟨3514551, 0x1810c15608b01684ac2521211c18b1460702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part073Safe : Family 1 12 odd12Part073 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part074 : List Profile := [
  ⟨3514587, 0x10800c70a1e90168d141c60271e0869c24702c⟩,
  ⟨3514599, 0x87a41563450a082240ca02d0638e0c78302c⟩,
  ⟨3514605, 0x5681341164430f482ac6c60c70a0828c58b000⟩,
  ⟨3514679, 0x1080246ca3851a280b4202025143861460702c⟩,
  ⟨3514727, 0x108d940160ab1a285040ca02d0638e0c60702c⟩,
  ⟨3514739, 0x290808470a0251a280b40ca1471e08a1c30b000⟩,
  ⟨3514775, 0x10801405a3651c2809c68a063143878460702c⟩,
  ⟨3514791, 0x281840863651c28d1405a2870c2878460702c⟩,
  ⟨3514803, 0x2685ac20208d0168d9468a0251138a1c247000⟩,
  ⟨3514805, 0x2185ac11a0c31c280b468a1e91f082943c3000⟩,
  ⟨3514806, 0x22181342d608d1b28d142020c311387842c7000⟩,
  ⟨3514823, 0x2808468a0ab03280b43d20c71c1861478302c⟩,
  ⟨3514835, 0x29080848863851a2809c18e1470e08f04247000⟩,
  ⟨3515031, 0x10801415612b016842c68a2c50648e0c24702c⟩,
  ⟨3515061, 0x56813415608b1b280b41923630138a1c243000⟩,
  ⟨3515079, 0x1080146ca38503280b41923630d3829c34702c⟩,
  ⟨3515091, 0x290808470a1430d484a42160c71f0861c24b000⟩,
  ⟨3515094, 0x29081348860ab04581946c60c90528b14303000⟩,
  ⟨3515109, 0x28082b409a08b06482ac6c63e10138294303000⟩,
  ⟨3515159, 0x180846ca0ab016842c68a3830c2819c44302c⟩,
  ⟨3515189, 0x290810c04a08d1c280b468a3e10a38614443000⟩,
  ⟨3515207, 0x8d9405a0c7113823468a0650a18e0c30b02c⟩,
  ⟨3515219, 0x290808470a267063842c2861291f0861424b000⟩,
  ⟨3515237, 0x290810c11a0251c28d1405a1471f0888430b000⟩,
  ⟨3515249, 0x521012889c68a02d0858f842922210c2c00a001004⟩,
  ⟨3515271, 0x81846ca02d0858d1444e1851c182943c302c⟩,
  ⟨3515283, 0x290808405a0c31a2842c44e1491438b14403000⟩,
  ⟨3515285, 0x290813411a02d01382ac1923e105284a430f000⟩,
  ⟨3515286, 0x290813488608b085830c44e0a50948b14383000⟩,
  ⟨3515301, 0x28082b409a08d0128d1444e3e1052840c30b000⟩,
  ⟨3515313, 0x290813411a0250168d1444e1210138f84443000⟩,
  ⟨3515316, 0x26910c15a08d06182ac3d2345081829458b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part074Safe : Family 1 12 odd12Part074 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part075 : List Profile := [
  ⟨3515483, 0x8e1411206309580b41c21291028f8454702c⟩,
  ⟨3515671, 0x82b405a12b055818c11a383152819c44b008⟩,
  ⟨3515719, 0x80b46ca0ab032831c1122a51c1819c0d302c⟩,
  ⟨3515927, 0x180841563e3095842c0522c5094849414f02c⟩,
  ⟨3515975, 0x948405a0ab044831c21614b1c1829c487024⟩,
  ⟨3515987, 0x290808470a4430a1831c2161290c3849458b000⟩,
  ⟨3515990, 0x29081048860ab0a4842c18e1290928b1430f000⟩,
  ⟨3516167, 0x818405a365055842c7062a50c2819c44302c⟩,
  ⟨3516179, 0x29080840c602d085889c68a3830a588044c3000⟩,
  ⟨3516181, 0x8860ad0558d942923630c3898424b000801401200d008⟩,
  ⟨3516182, 0x20910c15a0ab1b2818c29210b1a2898424b000⟩,
  ⟨3516227, 0x290808405a0c71138d142163830a58614403000⟩,
  ⟨3516229, 0xad0168d9418e0ab0858d147061470c2c002005004⟩,
  ⟨3516230, 0x41056910c6ca3850638d1428e0690d1c00201100e⟩,
  ⟨3516471, 0x30810c2560091a280b42420ab1c18b1460702c⟩,
  ⟨3516475, 0x11802418212b016811c5ca3450158b1460702c⟩,
  ⟨3516567, 0x2808404e02d09582ac68a0c91c1848c78302c⟩,
  ⟨3516583, 0x30810c0161e90558d1405a0a5015891478302c⟩,
  ⟨3516595, 0x8085ac11602d0238d9470a0c91b18a1c247000⟩,
  ⟨3516597, 0x21822c2d602d0f4809470a0a51b18f84247000⟩,
  ⟨3516598, 0x280810c2d608b055832414a3631c18724247000⟩,
  ⟨3516695, 0x182b47c60471b28d145ca08d0338614387008⟩,
  ⟨3516723, 0x290811c8860630468e142521030a3888c58b000⟩,
  ⟨3516807, 0x818404e3651a280b45ca02b052878460702c⟩,
  ⟨3516819, 0x290811c05a027061823470a1290a38f84447000⟩,
  ⟨3516821, 0x290813418602701682341561470948f84447000⟩,
  ⟨3516822, 0x290818488604d0048d1430a227052872440f008⟩,
  ⟨3516835, 0x52101080b470a02b1b1851c3c2223162c00200d008⟩,
  ⟨3516849, 0x2685ac88608d1b28094242227094840c447000⟩,
  ⟨3516850, 0x290910c08e1010468e142520c90c2888c393000⟩,
  ⟨3517463, 0x818415a12b0168b9454a14b0158a8424f008⟩,
  ⟨3517467, 0x808c18212b0168b940561291028b1454702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part075Safe : Family 1 12 odd12Part075 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part076 : List Profile := [
  ⟨3517469, 0x11830408e0ad0168d940563851a28a04607000⟩,
  ⟨3517703, 0x94040c20ad0558a9470606714081a4153008⟩,
  ⟨3517715, 0x290802408e0630168e1411a3450a58a1c543008⟩,
  ⟨3517717, 0x4705680b411a12b1c280ac68a147162c00200d008⟩,
  ⟨3517718, 0x29081848860090238e1468a14b0c2870c607008⟩,
  ⟨3539895, 0x280800c882403026823404e067053888438302c⟩,
  ⟨3540711, 0x910c8c22a7045809429626105181a43c702c⟩,
  ⟨3540791, 0x1910c8c20431538234296261053880424b02c⟩,
  ⟨3540795, 0x910c8c22a704683041ca14b0b2888424b02c⟩,
  ⟨3540839, 0x940488240304680940ce261032829c38f02c⟩,
  ⟨3540846, 0x290910c8c204b04683142960e5084890438f000⟩,
  ⟨3541467, 0x280800c882403045809c08a0670d2870c24f02c⟩,
  ⟨3541819, 0x280800488240306082341ca029100888c24b02c⟩,
  ⟨3541875, 0x290910c8c204b046818c2121490d18724443000⟩,
  ⟨3541911, 0x2808004882403013818c116029110849424f02c⟩,
  ⟨3541915, 0x280800c882403045811404e029110849424f02c⟩,
  ⟨3541917, 0x280813488222920182341860270528494403000⟩,
  ⟨3542247, 0x910c8c22a70458094296281034828c3c702c⟩,
  ⟨3542253, 0x290910c8c208b026828414a2a10c1881c393000⟩,
  ⟨3542331, 0x3153910480608d02283845421650b1c0b2051012⟩,
  ⟨3542379, 0x290910c8c204b04683142961090d28394387000⟩,
  ⟨3542429, 0x290910c8c204d04683841862a10f0888c393000⟩,
  ⟨3542457, 0x290910c8c204d046852c1860270f1870c2cb000⟩,
  ⟨3542471, 0x8184886461153852c21228110386043c702c⟩,
  ⟨3542475, 0x521221918409a14b0848a0440e1e30c0c00200d004⟩,
  ⟨3542477, 0x290910c8c20a102682342962a11118784303000⟩,
  ⟨3542478, 0x2219184142229153812c11a14b0728784387000⟩,
  ⟨3542583, 0x910c8c22a7042818c29610b15089042cb02c⟩,
  ⟨3542587, 0x910c8c2023153818c2162a1120859439302c⟩,
  ⟨3542631, 0x8184886461153842c2822a10b2890415302c⟩,
  ⟨3542638, 0x28091040962e7041900c18a0a70828a0438f000⟩,
  ⟨3542643, 0x290910c8c204b042818c29610b14086942cb000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part076Safe : Family 1 12 odd12Part076 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part077 : List Profile := [
  ⟨3542646, 0x28091045ce04b20182140c61490828a042cb000⟩,
  ⟨3542685, 0x280918408e2e7045830405614b0f18a0438f000⟩,
  ⟨3542727, 0x8184886461153842c2960a713086843c702c⟩,
  ⟨3542734, 0x290910c8c20a104581340d20a50d187243c7000⟩,
  ⟨3542748, 0x290910c8c208b06081345420a50c1881c393000⟩,
  ⟨3544631, 0x1810c8822a72018c9410e121130859424b02c⟩,
  ⟨3544635, 0x900c882325043830454e121130859424b02c⟩,
  ⟨3544694, 0x290910c8c204b043818c2960a3131859450b000⟩,
  ⟨3544871, 0x910454e403192821c0ce025053828c4c302c⟩,
  ⟨3544875, 0x290910c08a403046842418a067035898c483000⟩,
  ⟨3544877, 0x231811400e441192828454e0870a589842cb018⟩,
  ⟨3544878, 0x231910c08a2a7033823418a06b084859c4c3000⟩,
  ⟨3544886, 0x231910c0862a704683140ce06b0b3829c4c3000⟩,
  ⟨3544890, 0x290910c08a40304683140ce109035898c483000⟩,
  ⟨3545562, 0x290910c8c204d06082341ca1450e48b843c3000⟩,
  ⟨3545655, 0x280800c08608720184844c606b1048b8450b02c⟩,
  ⟨3545659, 0x940410e0c120180ac0d62e10148a1440702c⟩,
  ⟨3545718, 0x290910c806063043811c20206b1318b8450b000⟩,
  ⟨3545755, 0x940480608b06081ac2460290748b043cb02c⟩,
  ⟨3545899, 0x290811488640301282342921090358b04443000⟩,
  ⟨3545914, 0x290910c806047031823429206b0848b04443000⟩,
  ⟨3545970, 0x290910c0960632018234292109035880c443000⟩,
  ⟨3545995, 0x50123081344520670e48394216209110c00200d004⟩,
  ⟨3546010, 0x290910c8c20c3023852411a1090e48b04443000⟩,
  ⟨3546167, 0x18a9c10e1012018c940560470358a045c302c⟩,
  ⟨3546171, 0x10918454e0070708c940c62810b38b841d302c⟩,
  ⟨3546222, 0x231910c54e04b050821c29628103581a42cb000⟩,
  ⟨3546230, 0x221918454e2e7025821c0c614b140828c2cb000⟩,
  ⟨3546297, 0x290918488604d045840418a1c9160860c50b000⟩,
  ⟨3546411, 0x290910c8c204506282342120670b38a0438f000⟩,
  ⟨3546426, 0x290910c8c204506082342ce067140871c2cb000⟩,
  ⟨3546507, 0x501231813429610903588241ca1e3142c00200d004⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part077Safe : Family 1 12 odd12Part077 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part078 : List Profile := [
  ⟨3546531, 0x280918c09a14b01380ac18a08d035878c447000⟩,
  ⟨3546537, 0x290918408a4430a5823404e0c50f1871c447000⟩,
  ⟨3546552, 0x290910c8c204d06182342961030f18a042cb000⟩,
  ⟨3547575, 0x1b2918409a08d00480b450e067012842430b02c⟩,
  ⟨3548391, 0x8a9c88208b201809c05a02505281a43c702c⟩,
  ⟨3548397, 0x290813411644105080b458a0ab0c18a8c14b000⟩,
  ⟨3548471, 0x1810c54e46104680b450e121112859448702c⟩,
  ⟨3548519, 0x8a9c88208d016900c0ca0c703386142cb02c⟩,
  ⟨3548583, 0x291840862a704580b450e0250c1889454702c⟩,
  ⟨3548615, 0x8a9c88208b016831c1560270a5860c54702c⟩,
  ⟨3549367, 0x2808b9c8c208b004813450e0a3090809458b018⟩,
  ⟨3549403, 0x280800c8c208b025838458a1a7093869430302c⟩,
  ⟨3549415, 0x29184116365025809c05a0c7015869440f02c⟩,
  ⟨3549421, 0x231812c11636522080b404e0c70d2850440f000⟩,
  ⟨3549555, 0x290812c11a44108080b48060250d28614447000⟩,
  ⟨3549591, 0x1918409a365016823404e067015888c3c302c⟩,
  ⟨3549619, 0x29081348c208d03380b41861091438b143c3000⟩,
  ⟨3549639, 0x28d9488204b04680b41560c7084861434b02c⟩,
  ⟨3549651, 0x290918409a08d03380b418e1090158b143c3000⟩,
  ⟨3550263, 0x30810c0122a722080b4242403140859454702c⟩,
  ⟨3550267, 0x808c8c22a706080b450e2c50b2890c0d302c⟩,
  ⟨3550299, 0x230608a9c00e04b20180ac252281093c0b205101a⟩,
  ⟨3550311, 0x81848c22a7016852c0ca1a70b281a454302c⟩,
  ⟨3550315, 0x230820c5ce04b15380b418e1050158b142cb000⟩,
  ⟨3550317, 0x290810c10646101680ac18e1a51628594547000⟩,
  ⟨3550318, 0x290910c086083230831c2ca0691508694393000⟩,
  ⟨3550323, 0x1094848c2101016831c58a02b0b28694547000⟩,
  ⟨3550326, 0x280918c0c20430a584a450e2a10b2871c0d3000⟩,
  ⟨3550375, 0x81848c22a7016809c50e14b03485943c702c⟩,
  ⟨3550381, 0x29081341160a122080b41561830a58a04547000⟩,
  ⟨3550407, 0x2822c88236502682ac05a027063860c54702c⟩,
  ⟨3550411, 0x230822c5ce365026831c05a02707180ac487000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part078Safe : Family 1 12 odd12Part078 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part079 : List Profile := [
  ⟨3550413, 0x290822c09a44101382ac18e02d0a5860c547000⟩,
  ⟨3550414, 0x22191845ce08b0258a9c18e0e30828b14303000⟩,
  ⟨3550435, 0x290918411604d016831c296027015881c487000⟩,
  ⟨3550437, 0x290822c09a44106380b404e0ab0a5860c547000⟩,
  ⟨3550438, 0x280822c5ce441026831c15614b0828a84303000⟩,
  ⟨3550441, 0x290918411604d06380b420a14b0158a8440f000⟩,
  ⟨3550444, 0x2808b9c116441025831c156141162828c34b000⟩,
  ⟨3550487, 0x8a9c882109016818c15608d0a5890c50302c⟩,
  ⟨3550515, 0x290910c08e08d03184a4806109033871c503000⟩,
  ⟨3550535, 0x910415602d1b282342120c7033861434b02c⟩,
  ⟨3550563, 0x2318a9c11a44102580b4282105063859458b000⟩,
  ⟨3550599, 0x81848c22a7016842405614b103878c50302c⟩,
  ⟨3550627, 0x290910c8c204d04683142961090c2890c387000⟩,
  ⟨3550659, 0x290918409a08d06380b42120670158b143c3000⟩,
  ⟨3550661, 0x290813411a44106380b42120ab0a58614487000⟩,
  ⟨3550662, 0x290910c8c204d046842418e0670c28784393000⟩,
  ⟨3552311, 0x10800c54e10101682ac50e2c509481a460302c⟩,
  ⟨3552315, 0x808c8c20c115380b450e2c5034859448702c⟩,
  ⟨3552366, 0x290910c8c204b043831c58a0e305181a4643000⟩,
  ⟨3552374, 0x2318a9c096325043910418e1410518b142cb000⟩,
  ⟨3552551, 0x818454e44101682ac30a14b084890c50b02c⟩,
  ⟨3552566, 0x280918c08608d062848450e129162871c603000⟩,
  ⟨3552675, 0x231940409a0c5046819c0d61850848a1c2cf000⟩,
  ⟨3553335, 0x818420236501680ac1563210948b0450b02c⟩,
  ⟨3553339, 0x1191840120c11b280b408e02b1908b0450b02c⟩,
  ⟨3553390, 0x29091840963250a0821c18e3210518b14413000⟩,
  ⟨3553398, 0x29091840963250a0821c18e3210518b14413000⟩,
  ⟨3553435, 0x1180246ca46102680b404e0630748b843cb02c⟩,
  ⟨3553459, 0x280813420208b173900c04a06b1608a1c247000⟩,
  ⟨3553465, 0x28081348c208b173840404a1c91608a1c247000⟩,
  ⟨3553498, 0x290918411604b0708c9458a0c70c08694413000⟩,
  ⟨3553650, 0x280811c45208d220900c18e067081861434b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part079Safe : Family 1 12 odd12Part079 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part080 : List Profile := [
  ⟨3553699, 0x280918c09a025046819c30a06b084859c50f000⟩,
  ⟨3553714, 0x290813488646106182340ce1031628784447000⟩,
  ⟨3553746, 0x280918c09a08d033842418e1290c28824393000⟩,
  ⟨3556155, 0x181b488208d07581247460e508480a424b02c⟩,
  ⟨3556211, 0x290910c11a0490318b1c8061090a4880438b000⟩,
  ⟨3556667, 0x83ac88208d03683042d20670728d0c1cf02c⟩,
  ⟨3556919, 0x1808488606d1638e8c216029053890424b02c⟩,
  ⟨3556923, 0x75808c00e0491538b1c0c63a308589942cb02c⟩,
  ⟨3557147, 0x22188a408a0c1036823458e4030a4890438b000⟩,
  ⟨3557163, 0x290811411a46107583142122650a5898438f000⟩,
  ⟨3557171, 0x290910c11a0631638124806109033880438f000⟩,
  ⟨3557177, 0x290811411a46107583144ca14b084898438f000⟩,
  ⟨3557178, 0x290811411a46107583144ca14b084898438f000⟩,
  ⟨3559898, 0x29081341160eb20191041860670838a14383000⟩,
  ⟨3559991, 0x1810c0da32504384842d22651a1898c0d702c⟩,
  ⟨3559995, 0x180840da0eb0b4842c24234303589944c702c⟩,
  ⟨3560054, 0x280918c092087031852458e10b1a1882438b000⟩,
  ⟨3560235, 0x290811488608d01284248061491638714443000⟩,
  ⟨3560250, 0x290910c09208d031900c2922c7084880438b000⟩,
  ⟨3560306, 0x290910c09606304691842921090b3880c2c7000⟩,
  ⟨3560346, 0x290813488608d201830c28a1091638714403000⟩,
  ⟨3560370, 0x290910c09a0c3046900c212067035880c443000⟩,
  ⟨3560503, 0x231800c54e3250438b1c0921210518824687018⟩,
  ⟨3560507, 0x231808c00e2a706081241d62c703483a4687018⟩,
  ⟨3560983, 0x1808488606d1d1842c58e0a7014890424b02c⟩,
  ⟨3560987, 0x29080840c60eb230842c6862090a4898438b000⟩,
  ⟨3560989, 0x52106083ac882403053880c2922850e2c002005004⟩,
  ⟨3560999, 0x818464a06d1d1899458e0a305380a448302c⟩,
  ⟨3561003, 0x290808c00e46102483ac18a0691328d0c4c7008⟩,
  ⟨3561005, 0x290810c886087163829c8060c50a4871450b000⟩,
  ⟨3561006, 0x23194040920870a48b1c18a265034828c687000⟩,
  ⟨3561011, 0x231910c10e049153842c2422c70628d0c38b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part080Safe : Family 1 12 odd12Part080 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part081 : List Profile := [
  ⟨3561013, 0x290810c10e32522083142421691a1898c38b000⟩,
  ⟨3561014, 0x290910c10e0490318b1c806149085859438b000⟩,
  ⟨3561017, 0x280918c092087220831424210b1a1898c38b000⟩,
  ⟨3561018, 0x2319404092087220848418a10b1a1898c38b000⟩,
  ⟨3563891, 0x231823405a0252208d940920670328d0430b000⟩,
  ⟨3564599, 0x30810c01202d1538b1c2422870558a8c68702c⟩,
  ⟨3564603, 0x808c18206d0168b1c50e3a3034890c68302c⟩,
  ⟨3564851, 0x231910c11a049153818c2062c70a5890c2cb000⟩,
  ⟨3567671, 0x1810c0da02d090821c58e3a31438d8460302c⟩,
  ⟨3567675, 0x1080240da02d070818c58e3a31438d8460302c⟩,
  ⟨3567726, 0x231812c886141036821c58e0a30638d84687000⟩,
  ⟨3567734, 0x290812c64a08723085041462090638b14683000⟩,
  ⟨3567834, 0x231940409608b220838c0ca0c70c08b146c3000⟩,
  ⟨3567986, 0x280918c09608d104850418e06b0328b14683000⟩,
  ⟨3568050, 0x280918c09a08d06191040ce1070f0858c687000⟩,
  ⟨3568082, 0x280918c09a08d061819428a06b1048b14603000⟩,
  ⟨3568663, 0x10918c0120630168a9c58e14b1048a14603008⟩,
  ⟨3568667, 0x10918c1c20630758d9458e2091808a1438f000⟩,
  ⟨3568669, 0x52101183041d64410558b1450a3010e3c00a00100c⟩,
  ⟨3568679, 0x910c10e2a7163828c2960250b481a460302c⟩,
  ⟨3568683, 0x290808c00e443024918418a069162890c683008⟩,
  ⟨3568685, 0x231940400e0a1024821c58e14b1048a8c68300c⟩,
  ⟨3568686, 0x231910c0920871638a9c2960c505181a4603000⟩,
  ⟨3568691, 0x2319404202049043818c0d62091628a8c683000⟩,
  ⟨3568693, 0x231910c0920870908a9c18a2c70518a8c687000⟩,
  ⟨3568694, 0x231910c0920870908a9c1462c70628a8c687000⟩,
  ⟨3568697, 0x231830409208709080b458e2a71048a8c687000⟩,
  ⟨3568698, 0x23194040920c104384840d62091628a8c683000⟩,
  ⟨3572151, 0x18f8c256403046813404e345091819c38302c⟩,
  ⟨3572187, 0x184ac80608d0d4811470634503286840cf02c⟩,
  ⟨3572407, 0x2100284ac8060250138d14706125091c0b205101e⟩,
  ⟨3572455, 0x280800415a40304480942163451c182942c3018⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part081Safe : Family 1 12 odd12Part081 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part082 : List Profile := [
  ⟨3572535, 0x1095900c11a0631c18d14202201092c0b2051016⟩,
  ⟨3572583, 0x94048060890128e0c68a10b0b088840cf02c⟩,
  ⟨3572595, 0x29086a411a403220812c04a1090a488842c3000⟩,
  ⟨3572631, 0x18f8c256403013813411a3450e0819c24702c⟩,
  ⟨3572647, 0x28080048060ad046809404e383053819c2c7024⟩,
  ⟨3572659, 0x28088a409a08d201910404e0250a3848c2c7000⟩,
  ⟨3572661, 0x280813411a403056910404a0270a3829c2c7000⟩,
  ⟨3572662, 0x52122181348060c31a2842c28e2010b1c002009016⟩,
  ⟨3573149, 0x221823409a46109588a41860270a587043c7000⟩,
  ⟨3573191, 0x818454e1a9201910414a06908486843c702c⟩,
  ⟨3573195, 0x501231823488204d0a584241ca1e30e0c00200d014⟩,
  ⟨3573197, 0x280828409608d20188a48820a5072878438f000⟩,
  ⟨3573198, 0x2808284806229220812c11a0a5072878438f000⟩,
  ⟨3573447, 0x81848062a722086a42160a50d0829c3c702c⟩,
  ⟨3573527, 0x8f8c0c62a7042842c2962271308a9440302c⟩,
  ⟨3573575, 0x94040c2441113852c0d21090e3898440302c⟩,
  ⟨3573943, 0x291847c60ad095822c09a02703182a424f018⟩,
  ⟨3573991, 0x28080040c20ad2018d1414a0271c1881c2c3018⟩,
  ⟨3574075, 0x101184ac1822271c18d141ca1c9093c0b2051012⟩,
  ⟨3574107, 0x180842561a91138d143920e1015869424f02c⟩,
  ⟨3574123, 0x290809435240302582348821090d28504387000⟩,
  ⟨3574131, 0x29086a48c208d02580947061050a08724447000⟩,
  ⟨3574167, 0x281847c602702684ac44e34509182a424f02c⟩,
  ⟨3574195, 0x290910c09a461046809c04a1470e4848c447000⟩,
  ⟨3574215, 0x94040c202b013889c68a0a5103869415302c⟩,
  ⟨3574227, 0x290910c8c204d046830c04e1470e4888c3c3000⟩,
  ⟨3574327, 0x301082b42564030808e0c14e125093c0a2049016⟩,
  ⟨3574375, 0x11f1822415a4030128d142160290b0c0aa029018⟩,
  ⟨3574387, 0x23184ac1124430258d1404a10b0e4850434b000⟩,
  ⟨3574390, 0x231910c25604b044818c68a149082872440f000⟩,
  ⟨3574423, 0x281847c612b013900c09a345091849424f02c⟩,
  ⟨3574471, 0x94040c20ad2018d142160a51c18604347018⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part082Safe : Family 1 12 odd12Part082 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part083 : List Profile := [
  ⟨3574483, 0x23184ac11604b0d4910418610b0a1872434b000⟩,
  ⟨3574486, 0x290910c8c204b045830c14a10b0e4868c34b000⟩,
  ⟨3574551, 0x301084ac80602b08580a468a201092c0b2051016⟩,
  ⟨3574579, 0x521221811c0c634511385242161c9110c002009016⟩,
  ⟨3574599, 0x94040c202b113842c68a0a9014868c44302c⟩,
  ⟨3574611, 0x290818c88646102582342121490e4868c443000⟩,
  ⟨3574627, 0x290918435204b04680940561090a48724443000⟩,
  ⟨3574641, 0x29091840961a904680940561090a48724443000⟩,
  ⟨3574642, 0x23186a409606322082342561490848724403000⟩,
  ⟨3574663, 0x280818400a027026889c056345054881c44302c⟩,
  ⟨3574675, 0x231910c09a027095830c11a3450a38724403000⟩,
  ⟨3574677, 0x231910c09a0c301382342561471a28724403000⟩,
  ⟨3574678, 0x52122181348c20c3085851c392201111c002009016⟩,
  ⟨3574875, 0x1808c25604b20186a488206503488141cf02c⟩,
  ⟨3574983, 0x281847c62a7201812c54a0650348a0434302c⟩,
  ⟨3575063, 0x182b454e461023823429602b0848a84387028⟩,
  ⟨3575067, 0x443230811c5ce12b031852c2122a10e3c002009012⟩,
  ⟨3575069, 0x2282b48860c1230823425614b150871c40b000⟩,
  ⟨3575111, 0x818454e1a920180ac0ca0671038a9438702c⟩,
  ⟨3575115, 0x52122191840960e308487240d21a5140c00200d004⟩,
  ⟨3575117, 0x290828488604b23082342960e50d28814387000⟩,
  ⟨3575118, 0x22182848c20ad153812c11a14b0728814387000⟩,
  ⟨3575175, 0x81847c62a7013889c0d20a5152878415302c⟩,
  ⟨3575189, 0x280813418608d056809c88214b113870c40b000⟩,
  ⟨3575235, 0x521221918409a14b08481a43861e1150c00200d004⟩,
  ⟨3575237, 0x52122181348c214b084860c40e2a10e1c00200d004⟩,
  ⟨3575238, 0x2908184886461026852c2121831038a84387000⟩,
  ⟨3575319, 0x8f8c8c22a7031821421614b150890440b02c⟩,
  ⟨3575367, 0x81848c23e3153842c2860a70548a8448302c⟩,
  ⟨3575379, 0x290910c0c6403044811c68a10b0a48494483000⟩,
  ⟨3575382, 0x231910c09606309582242921051a2872440f000⟩,
  ⟨3575431, 0x81847c6461153842c5420a9052881430702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part083Safe : Family 1 12 odd12Part083 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part084 : List Profile := [
  ⟨3575445, 0x290910c8c204d061822c04e0a50e4881c3c7000⟩,
  ⟨3575491, 0x521230812c2961a90858604706205120c00200d004⟩,
  ⟨3575493, 0x521025918435210b0528724706183102c002009006⟩,
  ⟨3575494, 0x28081848c604b220842c14a1c9053868c34b000⟩,
  ⟨3575505, 0x290910c8c20c30458134296027092890440f000⟩,
  ⟨3575508, 0x22191845ce0c3045811c54e1050528724543000⟩,
  ⟨3580087, 0x3021822c05a12b0558e0c58a121094c0b203d018⟩,
  ⟨3580123, 0x3025900c11612b071809c7061290c0c0b205101e⟩,
  ⟨3580135, 0x51b2812c1120ab1a2819418e3830b0c0b205101e⟩,
  ⟨3580141, 0xad0258d9468a02d055831c04e1411c1c00200901e⟩,
  ⟨3580215, 0x4810c11a12b016818c1563831a2819c44b02c⟩,
  ⟨3580263, 0x8d9411a0ab1a280b418e383032819c30b02c⟩,
  ⟨3580275, 0x29082340960250d4900c2521091c185042c7000⟩,
  ⟨3580311, 0x823405a12b013818c8063831a2819c3c302c⟩,
  ⟨3580327, 0x282b46ca043046809444e3831a286142c7028⟩,
  ⟨3580339, 0x290813411a02d012900c28e1290848a1c30b000⟩,
  ⟨3580341, 0x290813411a46101280b428e2c50848a1c247000⟩,
  ⟨3580342, 0x290813488608d06182ac2522c5084851c2c7000⟩,
  ⟨3580359, 0x28d9409a08d22080b418e10911386143c302c⟩,
  ⟨3580371, 0x290813411a02d201910418e147084878430b000⟩,
  ⟨3581019, 0x231940409608906381940d24410a5881438f000⟩,
  ⟨3581127, 0x2808454e40301380b418e441151881430702c⟩,
  ⟨3581131, 0x231940418e04d013822c88214b0348684487000⟩,
  ⟨3581133, 0x290828409a461221822c3062c51518294343000⟩,
  ⟨3581134, 0x29086a48c204b045831c0ca14b0348e0c343000⟩,
  ⟨3581207, 0x80b425608d03182ac212383094819c44b02c⟩,
  ⟨3581255, 0x8d9405a0c705582240ca0691c18a940cf02c⟩,
  ⟨3581319, 0x818454e02d220900c2120a50c2878454702c⟩,
  ⟨3581379, 0x290813418e08d016910429610911386143c3000⟩,
  ⟨3581381, 0x280813411a0ad063910404e14b113860440b000⟩,
  ⟨3581382, 0x290813435208d06391040ca14b0c0889c40b000⟩,
  ⟨3588411, 0x181b41d608d0228b1c7060e11138d0c2c702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part084Safe : Family 1 12 odd12Part084 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part085 : List Profile := [
  ⟨3588443, 0x463095818c1d604b1c18b1c1c61091d0c00200900e⟩,
  ⟨3588459, 0x280918c04a04904681947062c70b0851c687000⟩,
  ⟨3588467, 0x29086a411a02502591840ca3830a08d0c2c7000⟩,
  ⟨3588570, 0x2684ac45208d07591048060c30a3841c383000⟩,
  ⟨3588663, 0x82b40da2c7042818c2d210b0148994687028⟩,
  ⟨3588711, 0x81840da1a90b4819468a029132858474302c⟩,
  ⟨3588723, 0x2319404112049032809468a1411c18e8438b000⟩,
  ⟨3588726, 0x56910c0da04904491840c61490858d0c38b000⟩,
  ⟨3588790, 0x56910c0da04d04591841861070528e8438b000⟩,
  ⟨3588822, 0x5684ac0961a9045900c18610b2208524343000⟩,
  ⟨3588838, 0x280818415a049220900c2161490538714347000⟩,
  ⟨3588915, 0x290910c0c608d0248b1c806109100852438b000⟩,
  ⟨3588947, 0x290818c886085025900c2163450a48884347000⟩,
  ⟨3588963, 0x29086a411a025220812c8061090b08524443000⟩,
  ⟨3588977, 0x290910c04a08d0258b1c8061090a48584443000⟩,
  ⟨3588978, 0x29081240c61a904691048061090a4880438b000⟩,
  ⟨3589042, 0x290910c09a08d0618b1c8061090a38704443000⟩,
  ⟨3589403, 0x10918c1820eb09591041ca1470e38814743000⟩,
  ⟨3589655, 0x180847c606d0858e8c58e029120829c24b02c⟩,
  ⟨3589907, 0x10918c8860631638a9c21614b120881438b000⟩,
  ⟨3596343, 0x818415a3e303684841462c70b48d84687018⟩,
  ⟨3596347, 0x10918c01206d01683840c62c71438d84687018⟩,
  ⟨3596379, 0x231812c0c602d0448d941c60651a28e0450f000⟩,
  ⟨3596391, 0x818415a06d0a086a41463450b48e0c743018⟩,
  ⟨3596395, 0x231812c0ca0892218d9418e0e30b08d14703000⟩,
  ⟨3596397, 0x28082b40960a1044838c68a1612018e0450f000⟩,
  ⟨3596398, 0x280918c09608907185840ca3450638e0c743000⟩,
  ⟨3596403, 0x231812c11202d01281946ca1411a28e0450f000⟩,
  ⟨3596406, 0x280812c15a0890a0828c1564410638e04687000⟩,
  ⟨3596470, 0x2908184886009024828c1561211638e04687018⟩,
  ⟨3596494, 0x2582b4142443036918430208b0528e0458b000⟩,
  ⟨3596502, 0x2582b488608b2308d941861070528684703000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part085Safe : Family 1 12 odd12Part085 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part086 : List Profile := [
  ⟨3596506, 0x290812c11646107186a418e1810328e0c743000⟩,
  ⟨3596508, 0x290812c1160e123086a418e1a10918e0c743000⟩,
  ⟨3596518, 0x56812c88606d04585048c20c70518e0458b000⟩,
  ⟨3596524, 0x56812c88636504591842820c70838684703000⟩,
  ⟨3596595, 0x231823404a02d0248d942521470848614707000⟩,
  ⟨3596627, 0x10918c0da02d063851c2121290c28e0c743000⟩,
  ⟨3596643, 0x1288a411a04b03291842823650d48e0c2c7000⟩,
  ⟨3596657, 0x280918c04a08d024840c2521471c18614687000⟩,
  ⟨3596658, 0x36812c45208d0d4840c2520c70a08e0c807000⟩,
  ⟨3596722, 0x231910c09a08d0618d9428e1090f08b1c2c7000⟩,
  ⟨3596754, 0x231813411a365063851c3524410848704247000⟩,
  ⟨3597335, 0x918c0c23e30958b1c296069121881438f008⟩,
  ⟨3597339, 0x10918c1c20630758b1c6ca2871028a8c38f000⟩,
  ⟨3597341, 0x521011830405a0ab1638a1c4863431c0c00a00100c⟩,
  ⟨3597454, 0x20918c142443036829458e069121871c687000⟩,
  ⟨3597587, 0x10918c0c602d036842450e2c70a5890c703000⟩,
  ⟨3604919, 0x280802c11a04d20190842420c908487842c702c⟩,
  ⟨3604955, 0x280800c45204d04691048060270338704247014⟩,
  ⟨3605175, 0x587a4806421133821409a025085829424702c⟩,
  ⟨3605223, 0x6100587a4806421026819414a0a70d0c0b205101e⟩,
  ⟨3605303, 0x28080840164032108094216029110829c24b02c⟩,
  ⟨3605307, 0x940411a403210809444210907280a424b02c⟩,
  ⟨3605351, 0x280802c11a403210812c04a029110828c14f02c⟩,
  ⟨3605358, 0x28085ac09608d220900c1421490b1880430f000⟩,
  ⟨3605363, 0x28085ac11a04b220900c04a1090a488842c3000⟩,
  ⟨3605399, 0x87a480642101382344ce063014870444302c⟩,
  ⟨3605403, 0x28088a409a08d220900c04e0c30338704443000⟩,
  ⟨3605405, 0x280813445208d220900c1920270528704247000⟩,
  ⟨3605415, 0x2808184016403210813421606705387842c702c⟩,
  ⟨3605427, 0x28085ac09a08d220900c04a067084858c247000⟩,
  ⟨3605429, 0x28085ac09a08d220900c04a0a5091842424b000⟩,
  ⟨3605430, 0x28085ac09a08d220900c1920a50848704247000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part086Safe : Family 1 12 odd12Part086 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part087 : List Profile := [
  ⟨3605735, 0x280802c116421201813414a06506481a434302c⟩,
  ⟨3605741, 0x5010b5813488240306482943060a30b2c00200901e⟩,
  ⟨3605815, 0xb0218a9c11a421201818c0ce1650b1c0b2051012⟩,
  ⟨3605819, 0xb0468a9c08a42120183040ce1650b1c0b2051012⟩,
  ⟨3605863, 0x581848862a7230812c29606503485942c702c⟩,
  ⟨3605867, 0x22188a48c204b0468a9c18a0650a583942c7000⟩,
  ⟨3605869, 0x44302588a411a46115383142960e50b1c002025008⟩,
  ⟨3605870, 0x22188a48c204b153823418a14b03283942c7000⟩,
  ⟨3605917, 0x28088a411a04d220900c04e0c90528704307000⟩,
  ⟨3605927, 0x221802c0c24610f4813429606908487842c702c⟩,
  ⟨3605933, 0x290910c11a461026852c1920e508487842c7000⟩,
  ⟨3605941, 0x22182342d604d23087a418a14b084860c2c7000⟩,
  ⟨3605945, 0x22182342d646102687a42960c3084858c3c3000⟩,
  ⟨3605959, 0x9404842027201822c14a0c9034878438f02c⟩,
  ⟨3605963, 0x290910c8c200704681341921090a583943c3014⟩,
  ⟨3605965, 0x28088a411a04d220809c8060c9052860c383000⟩,
  ⟨3605966, 0x28088a488204d046900c0ca0c90528394383000⟩,
  ⟨3606071, 0x10802c8c22a7133840480202512081a424b02c⟩,
  ⟨3606075, 0x10802c8c22671539004216025120848424b02c⟩,
  ⟨3606119, 0x30802c8c204b153899c80210b120850c2c302c⟩,
  ⟨3606126, 0x290812c106267220900c18a06513081a438f000⟩,
  ⟨3606131, 0x22185ac0964610428a9c2160630a589042cb000⟩,
  ⟨3606134, 0x22185ac09646115382142160630a589042cb000⟩,
  ⟨3606173, 0x231820400e04d13391043d210b0a58984307010⟩,
  ⟨3606183, 0x10802c8c226715380948020a303482943c702c⟩,
  ⟨3606197, 0x280918c09a08b220831421614b1308494307000⟩,
  ⟨3606215, 0x3080148c22670f4842c80204d0d1860448302c⟩,
  ⟨3606222, 0x231940488204d04583240ca14b13081a4343000⟩,
  ⟨3606236, 0x231940409a441045842c1922610a5860c343000⟩,
  ⟨3606243, 0x280918c116441026832429602712081a4343000⟩,
  ⟨3606245, 0x280918c116441026842c19214b0c18984343000⟩,
  ⟨3606246, 0x280918c88204d045832429606513081a4343000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part087Safe : Family 1 12 odd12Part087 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part088 : List Profile := [
  ⟨3606295, 0x918454e267042818c216401033898440302c⟩,
  ⟨3606299, 0x2218304452461022823454e14b100898424b000⟩,
  ⟨3606301, 0x22910c8c20c1114823454e14b100898424b000⟩,
  ⟨3606311, 0x30802c0862a7210900c4ce06703488042c702c⟩,
  ⟨3606315, 0x28081142d608d2208314806067084890438f000⟩,
  ⟨3606317, 0x290810c016443046918418a14b120861c38f018⟩,
  ⟨3606318, 0x28085ac08a08d220900c18a067120842438f000⟩,
  ⟨3606323, 0x10910c2d6461153831421614b092890430f000⟩,
  ⟨3606325, 0x21910c2d608d2308a9c18a14b092890430f000⟩,
  ⟨3606326, 0x21910c2d6461153823418a14b120849430f000⟩,
  ⟨3606329, 0x22910c2d608d2308a9c18a14b084890424b000⟩,
  ⟨3606330, 0x22181142d608d2308a9c18a14b084890424b000⟩,
  ⟨3606343, 0x94040c242120184240ce069130871c40302c⟩,
  ⟨3606350, 0x290910c0960a123082342961a30e3890430f000⟩,
  ⟨3606371, 0x221812c2d608d2308a9c18a14b0848584483000⟩,
  ⟨3606373, 0x25823488616b2308a9c18a14b0848584483000⟩,
  ⟨3606374, 0x221812c2d64610468a9c18a14b0848584483000⟩,
  ⟨3606378, 0x290910c09608d2308314296109120839438f000⟩,
  ⟨3606380, 0x290910c09608d2308314296241084839438f000⟩,
  ⟨3606711, 0x221802c3d208b021918414a06312282a424f02c⟩,
  ⟨3606843, 0x280802c11a045210900c04a067122840c44702c⟩,
  ⟨3606935, 0x910c3d2461013822c0c60a512282a424f02c⟩,
  ⟨3606939, 0x290910c8c204d046809c0ce0c30e4888c3c3000⟩,
  ⟨3606941, 0x290910c09a46104683841920e50e48784447000⟩,
  ⟨3606963, 0x28085ac8c204d080823419202b0e4888c3c3000⟩,
  ⟨3606969, 0x290910c09a46104683242420270e4888c3c3000⟩,
  ⟨3607095, 0x28080040c216b2108404806245053849424f014⟩,
  ⟨3607099, 0x94042d6023210900c04a10b0c3849448b014⟩,
  ⟨3607191, 0x180843d2027133908414a2e5093848c15302c⟩,
  ⟨3607195, 0x1910c5ce04723087a41160270e48524247014⟩,
  ⟨3607197, 0x280918c09a08b220809c1920a5091872440f000⟩,
  ⟨3607319, 0x501001811c11a06717280ac212221054c0b2049016⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part088Safe : Family 1 12 odd12Part088 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part089 : List Profile := [
  ⟨3607323, 0x290910c18246102382340ce0e50e48914447000⟩,
  ⟨3607325, 0x290811c18244113382348060e50a48494443000⟩,
  ⟨3607339, 0x28081142d602504691040ce1091c28724443000⟩,
  ⟨3607347, 0x28085ac08e06304691040ce3850848724443000⟩,
  ⟨3607353, 0x28081142d608d22080948061490848494443000⟩,
  ⟨3607354, 0x280811c2d608d220818c70a0670848724443000⟩,
  ⟨3607431, 0x81843d2461013899c0560a5054881c48b02c⟩,
  ⟨3607435, 0x290910c08a461064809c11a1c90a48804447000⟩,
  ⟨3607437, 0x290910c8c204d06482341ca0a50e48424403000⟩,
  ⟨3607438, 0x290910c8c204d04683241ca0a50848724403000⟩,
  ⟨3607443, 0x290809c88204713382348060c30a4888424b000⟩,
  ⟨3607445, 0x290813404e0c304691044ce4030528494403000⟩,
  ⟨3607446, 0x50123181348820c3085819c392201111c002009016⟩,
  ⟨3607449, 0x280918c08e44106482342920e50e48424443000⟩,
  ⟨3607450, 0x280918c88204704683242920e50848724443000⟩,
  ⟨3607452, 0x280918c88204704683242920e50848724443000⟩,
  ⟨3607607, 0x28080040c2461173848414640114089142cb018⟩,
  ⟨3607611, 0x28080848c22e700383840c6401140859448b018⟩,
  ⟨3607709, 0x221811c1162e723087a4186027052872448b000⟩,
  ⟨3607719, 0x910c8c208b0f4809414614b0348a0448b02c⟩,
  ⟨3607725, 0x290910c116461050813414a1831038a84393000⟩,
  ⟨3607733, 0x290810c116443230830c14a1c9150881c48b000⟩,
  ⟨3607737, 0x290910c11646102684041922810e4860c40f000⟩,
  ⟨3607831, 0x280800c8c2047084823429602b150891438702c⟩,
  ⟨3607835, 0x290910c18204723082340ce0e5122888c393000⟩,
  ⟨3607837, 0x280811c182229230823429602b1508914387000⟩,
  ⟨3607851, 0x290910c08a46104683140ce1091228a04393000⟩,
  ⟨3607859, 0x290910c8c208d023818c0ce1091228724503000⟩,
  ⟨3607865, 0x290910c08a0c104691842962a11228594387000⟩,
  ⟨3607866, 0x290910c08a08d23083040ce2451408594393000⟩,
  ⟨3607943, 0x81848864610f48424296069140878438f02c⟩,
  ⟨3607947, 0x290910c8c208d0648134296109140860c383000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part089Safe : Family 1 12 odd12Part089 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part090 : List Profile := [
  ⟨3607949, 0x290910c1424610468134296183150888c383000⟩,
  ⟨3607950, 0x221828408a229230823454e14b0f08a84387000⟩,
  ⟨3607957, 0x290910c11a461026830c21214b150870c3c3000⟩,
  ⟨3607961, 0x290910c8c20e104681341862a111187243c3000⟩,
  ⟨3607964, 0x290910c8c208d07081341920e51118784393000⟩,
  ⟨3607971, 0x290910c8c208d026852c1920270c1870c2cb000⟩,
  ⟨3607977, 0x290910c11a461026852c1920270c18594387000⟩,
  ⟨3607985, 0x290910c11a461026830c2960270f1870c2cb000⟩,
  ⟨3607992, 0x290910c11a461026830c296103140878c2cb000⟩,
  ⟨3608087, 0x191844ce047153821421614b0158a8448302c⟩,
  ⟨3608091, 0x280830408e2e722082148062a10c38904293000⟩,
  ⟨3608093, 0x280811c1822e722082148062a10c38904293000⟩,
  ⟨3608103, 0x81848c2267153828c29602b150890440f02c⟩,
  ⟨3608107, 0x1094844ce461062842c29602b1208a8438f000⟩,
  ⟨3608109, 0x280810c0462e72208314806241150861c38f000⟩,
  ⟨3608110, 0x280810c102463220852c4822a10c3881c38f000⟩,
  ⟨3608115, 0x29082144ce047220818c80610b1208a84293000⟩,
  ⟨3608117, 0x280810c5ce0852208314806241150861c293000⟩,
  ⟨3608118, 0x280810c5ce44104283148061491208a8430f000⟩,
  ⟨3608121, 0x280830408e2e704291048061871208a84293000⟩,
  ⟨3608122, 0x280811c18208517391048062410c38a84293000⟩,
  ⟨3608199, 0x81844ce1e9210809c40e0a517282a430702c⟩,
  ⟨3608203, 0x290808c4ce461064809c09a02b1038724483000⟩,
  ⟨3608205, 0x280918c116441026832404e207052860c393000⟩,
  ⟨3608206, 0x280918c142441045813414a2070c18a84393000⟩,
  ⟨3608213, 0x280918c08e08b220830c21614b140849448b000⟩,
  ⟨3608217, 0x280918c08e08b220830c29610b140849448b000⟩,
  ⟨3608220, 0x221811c5ce461045838454e0c9140860c393000⟩,
  ⟨3609143, 0x2808084016101210809470a167142829c24b02c⟩,
  ⟨3609147, 0x940410e403210838404a18714284944c702c⟩,
  ⟨3609206, 0x290812c8c2087133818c802149142828c407000⟩,
  ⟨3609243, 0x231940409a08b06481ac8021230858514407000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part090Safe : Family 1 12 odd12Part090 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part091 : List Profile := [
  ⟨3609267, 0x280918c09a08b220830c2161450b38494407000⟩,
  ⟨3609655, 0x94042d60870808e140c606b2008a142cb018⟩,
  ⟨3609659, 0x2908084016443080818c70a06b0b38a142cb018⟩,
  ⟨3609710, 0x28085ac0960a1043900c282441142859438f000⟩,
  ⟨3609718, 0xb5812c8862a704391840c614b051859450b000⟩,
  ⟨3609785, 0x290801c09a325220900c1860270a285943c7004⟩,
  ⟨3610135, 0x18084886461153842c296203120829c24b02c⟩,
  ⟨3610139, 0x29080844ce461031852c21624110484944c7000⟩,
  ⟨3610141, 0x521060918464a14b0c38904412125131c002005004⟩,
  ⟨3610151, 0x94040c216b230828c052209053859c50b018⟩,
  ⟨3610155, 0x10918c0164430858a9c18a14b035861c483018⟩,
  ⟨3610157, 0x290810c04600b230910c18a1870b38a1438f018⟩,
  ⟨3610158, 0x20918c016325153852c8820c5051861c483018⟩,
  ⟨3610163, 0x2908084886461085831424a1670c385244c3000⟩,
  ⟨3610165, 0x280810c10e16b22083148061250c3852450b000⟩,
  ⟨3610166, 0x280810c2d6087220900c18a149092861c50b000⟩,
  ⟨3610169, 0x521230910c18a10b0c3859c24a2610a4c00a001004⟩,
  ⟨3610170, 0x521221918418a10b0b3861c292125130c00a001004⟩,
  ⟨3610198, 0x231812c10a267153818c2964410858904407000⟩,
  ⟨3610214, 0x290812c88646104383142960a30c38a144c7000⟩,
  ⟨3610226, 0x290812c886087080900c0c606b14285944c7000⟩,
  ⟨3610228, 0x280812c10e16b22083148060a30a48a1430f000⟩,
  ⟨3610251, 0x23194041160c9013813429606b10481a4483000⟩,
  ⟨3610265, 0x231940418208b02691042962030c1849450b000⟩,
  ⟨3610275, 0x290910c11604d20183140d60270a281a43c7000⟩,
  ⟨3610289, 0x28091842d604d045830c2162090a284942cf000⟩,
  ⟨3610338, 0x28085ac11604d06491048060650a281a4343000⟩,
  ⟨3610679, 0x28081840160430908b945c206b1048a142cf02c⟩,
  ⟨3610683, 0x28085ac18208702384840d6385170900450b000⟩,
  ⟨3610779, 0x45910c5ce1e9023809c8060c3035851448b000⟩,
  ⟨3610803, 0x45910c09a1e9173809c0d64030a28094247000⟩,
  ⟨3610809, 0x23181341161e9192910404e0250e48514247000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part091Safe : Family 1 12 odd12Part091 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part092 : List Profile := [
  ⟨3611159, 0x501001808480610b01481ac582209053c0b2025014⟩,
  ⟨3611163, 0x290818c1c2085133918408e401160891450b000⟩,
  ⟨3611165, 0x290808c182047230899c0562c10e4891450b000⟩,
  ⟨3611175, 0x280810c016087012900c05606b0148a145c302c⟩,
  ⟨3611179, 0x1094048c600b01281ac0561490b38b8450b008⟩,
  ⟨3611181, 0x280810c10e16b230809429202b0e48b8450b000⟩,
  ⟨3611182, 0x280810c1024630a481ac30e2090b38b0450b000⟩,
  ⟨3611187, 0x290840410e443023818c80606b1708a144c7000⟩,
  ⟨3611189, 0x290810c10e267012910424240314284944c7000⟩,
  ⟨3611190, 0x28085ac08e08703191048061490518b8450b000⟩,
  ⟨3611193, 0x290830410e04713391048061210928a144c7000⟩,
  ⟨3611194, 0x290830410e047221848480606b1708a144c7000⟩,
  ⟨3611275, 0x290808419226720181ac28a10b015880c48b000⟩,
  ⟨3611283, 0x280918c116027026851419206b200848c40f000⟩,
  ⟨3611289, 0x280918c11604d220832404e1450e4848c40f000⟩,
  ⟨3611290, 0x23183041160470f4851464a06b200848c4c7000⟩,
  ⟨3611671, 0x280800c0424630a580ac0d62e1140891424f008⟩,
  ⟨3611675, 0x290808c182443023900c0d628117089140d3000⟩,
  ⟨3611677, 0x280808c18204717391840562811708914393000⟩,
  ⟨3611687, 0x8a9c8c2087192852c04a02b0518b8450302c⟩,
  ⟨3611691, 0x1094048c600b062852c05606b1708a1448b008⟩,
  ⟨3611693, 0x280810c10e2e7230852c0560c51708a0438f000⟩,
  ⟨3611694, 0x21918c886087153852c18a06917081ac503000⟩,
  ⟨3611699, 0x231840410e2a7023818c64a06b1709004503000⟩,
  ⟨3611701, 0x21821c8864611738a9c2420c51708a04393000⟩,
  ⟨3611702, 0x21918c10e2a70908c948820c51708a04393000⟩,
  ⟨3611705, 0x60821c886461173811c54e1211708a04393000⟩,
  ⟨3611706, 0x231821c08e1010318a9c64a06b1709004503000⟩,
  ⟨3611787, 0x280918c116027026832429606b0c1882450b000⟩,
  ⟨3611801, 0x231822c08e0e10618c948821e90e48a0448b000⟩,
  ⟨3611811, 0x280918c11604d01385140d60c910481a42cf000⟩,
  ⟨3611817, 0x280822c8c204d173809c1921450c18724413000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part092Safe : Family 1 12 odd12Part092 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part093 : List Profile := [
  ⟨3611825, 0x280822c2024610268b9c1921c9104860c503000⟩,
  ⟨3611832, 0x60822c88616b23081343d21450e4860c40f000⟩,
  ⟨3612855, 0x2810c11602d0f48e1404a3631438b1424702c⟩,
  ⟨3612891, 0x231813411602d1b2809c1c6441063848c607000⟩,
  ⟨3612903, 0x5822c6ca02d1c281942820251b1812c34f02c⟩,
  ⟨3612909, 0x50102685ac11636320183241c6181143c002011012⟩,
  ⟨3612983, 0x8d9411a02d1c280940ce1090948a1c30b02c⟩,
  ⟨3613031, 0x1088a40163650128e140ca0671b1869c2c3028⟩,
  ⟨3613043, 0x29082340960250168e142121410948a1c58b000⟩,
  ⟨3613079, 0x10801405a3651c2842450e36306486143c302c⟩,
  ⟨3613095, 0x81846ca02d1c2908414a1090c2878460702c⟩,
  ⟨3613107, 0x2688a411a02d2308d9404a067143809c247000⟩,
  ⟨3613109, 0x231813411a1e9016809414a129084900430b000⟩,
  ⟨3613110, 0x221813445208d1b291841920a5081878430b000⟩,
  ⟨3613127, 0x2808405a1e91c2842418e3630c290043c302c⟩,
  ⟨3613139, 0x290813411a02d084900c18e06722086143c3000⟩,
  ⟨3613751, 0x30810c0122a701691842422870b28b1454702c⟩,
  ⟨3613755, 0x1085ac05a365080818c70a2870b28d8c487000⟩,
  ⟨3613787, 0x521221812c8c20c7071819458a0690e3c00200901a⟩,
  ⟨3613799, 0x818454e46101685040ca1650d38b1454702c⟩,
  ⟨3613803, 0xb5820c88646102581946ca0c70b281a438f000⟩,
  ⟨3613805, 0x2185ac1064431b2831c6c638512185942c3000⟩,
  ⟨3613806, 0x2185ac1064431b2831c70a3630b28584487000⟩,
  ⟨3613811, 0x1094042d6385032831c88214b0b28584607000⟩,
  ⟨3613814, 0x280818408616b1c2852c2ca3631438584487000⟩,
  ⟨3613975, 0x80b454e10903182ac11a28703384a444b02c⟩,
  ⟨3613991, 0x30810c0162a723080b4296287034890c2cb02c⟩,
  ⟨3614003, 0x10948405a0c51c2842450e14b1b18614487000⟩,
  ⟨3614005, 0x2188a411a2a7062848405a461143890c58b000⟩,
  ⟨3614006, 0x280810c2d608d230818c50e14b0b2871c487000⟩,
  ⟨3614023, 0x818405a2a7055842430a14b1b1869c48702c⟩,
  ⟨3614051, 0x290823409602d0328e1418e4410a5859430b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part093Safe : Family 1 12 odd12Part093 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part094 : List Profile := [
  ⟨3614053, 0x2188a411a2a7230850418a02d1218a1c58b000⟩,
  ⟨3614054, 0x290910c8c204b046831c0ca14b0b2861438f000⟩,
  ⟨3614775, 0x610058d94242047172828c50e129181c0b205101a⟩,
  ⟨3614779, 0x16b016811c6ca101031918450e245181c00200901a⟩,
  ⟨3614871, 0x822c04e02d0f482940c62e5094900424f02c⟩,
  ⟨3614875, 0x290822c1c202d0269184192287162848c40f000⟩,
  ⟨3614877, 0x231822c09a02d1b2809c1920a501584a440f000⟩,
  ⟨3614887, 0x21802c11602d1b2829419202b0558d8c48b02c⟩,
  ⟨3614893, 0x21822c2d602d2308d941920a5015891440f000⟩,
  ⟨3614899, 0x290822c05a04701384841924031438d8c48b000⟩,
  ⟨3614901, 0x290822c09a02d064829404e441201848c40f000⟩,
  ⟨3614902, 0x22185ac1160471b291841860a30528914607000⟩,
  ⟨3614905, 0x290822c08e02d064848404e4031438d8c48b000⟩,
  ⟨3614999, 0x180b408e365084819c11a2e50c284a450f02c⟩,
  ⟨3615027, 0x290811c0c602d04691840ce1091228a1c58b000⟩,
  ⟨3615111, 0x2818409a1e9016809c056363201878444702c⟩,
  ⟨3615123, 0x290813405a4610138234186067200888c3c3000⟩,
  ⟨3615125, 0x23181341861e901682342120a52208b143c3000⟩,
  ⟨3615126, 0x290910c09a10923082341920a50918b14383000⟩,
  ⟨3615139, 0x10948404a02d0338424806363122861450f000⟩,
  ⟨3615153, 0x2688a411a4611b2832405a1210138a1c3c3000⟩,
  ⟨3615154, 0x221813420222904691846ca0c90c2870c3c3000⟩,
  ⟨3615767, 0x103080b454e14b0558a1c2522a1034c0b201101a⟩,
  ⟨3615771, 0x46302383840c602d1b29104502245181c00200901a⟩,
  ⟨3615773, 0x521023830405a461015852c502245181c00200901a⟩,
  ⟨3615783, 0x30810c0162a723080b42962870b281a448702c⟩,
  ⟨3615787, 0x2123080b45ce2a70a580ac2ca243140c00200d008⟩,
  ⟨3615789, 0x290810c10246101680ac2961651408914607000⟩,
  ⟨3615790, 0x280810c10216b230852c50e165034890c38f000⟩,
  ⟨3615795, 0x10918c20202d1b2818c8822810b28914607000⟩,
  ⟨3615797, 0x52102180b48c202b0a58a042ca245181c002009006⟩,
  ⟨3615798, 0x2808184086463143852c2521650e38a840d3000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part094Safe : Family 1 12 odd12Part094 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part095 : List Profile := [
  ⟨3615801, 0x52106080b48c202b0a58a042ca245181c00a001004⟩,
  ⟨3615802, 0x46322184040c63650b28a046c62430e3c00a009000⟩,
  ⟨3616007, 0x818454e10901682ac84214b12181a450302c⟩,
  ⟨3616019, 0x290811c0c602d084918411a067143891458b000⟩,
  ⟨3616021, 0x52102380b42124610a5861450e245181c002009006⟩,
  ⟨3616022, 0x290910c08e063084918411a14b0e38a04487000⟩,
  ⟨3616035, 0x10918418a2a701684245ce14b015890c503000⟩,
  ⟨3616049, 0x52123080b418a1090a5861450e245181c002005004⟩,
  ⟨3616050, 0x280918c08e0630468424252067143871c58b000⟩,
  ⟨3616823, 0x10802c202365016818c70a20918084a450b02c⟩,
  ⟨3616827, 0x290808405a0630808e14602129162882450b000⟩,
  ⟨3616878, 0xb5812c6ca3250a0821c8c20c70518c84413000⟩,
  ⟨3616886, 0xb5812c6ca32504391842820c70518c84413000⟩,
  ⟨3616923, 0x23181341c202d04587a41862c5094882450b000⟩,
  ⟨3616947, 0x231813405a08b0f4809404e1452008d8c247000⟩,
  ⟨3616953, 0x231813405a08b0f4809404e1451b1848c803000⟩,
  ⟨3616986, 0x23181341160e122187a458a0c70d0848c6c7000⟩,
  ⟨3617815, 0x10308a9c05a0ab0a58a1c252069180c0b2011016⟩,
  ⟨3617819, 0x1094841c206323080b458a209190890c50b000⟩,
  ⟨3617821, 0x521011830405a0ab1628d8c50e321121c00a00100c⟩,
  ⟨3617831, 0x21802c54e08723080b429602514381a460302c⟩,
  ⟨3617835, 0x10948401646106280b4296069143890c643008⟩,
  ⟨3617837, 0x290810c016087016852c8820c51c28c0450b00c⟩,
  ⟨3617838, 0x280810c2d60870a5831470a06b0348a1c603000⟩,
  ⟨3617843, 0x1085ac20202d0318d9470a4410b28a14487000⟩,
  ⟨3617845, 0x2185ac10e1210168a9c8c20c52008c0450b000⟩,
  ⟨3617846, 0x2185ac8860871b2848418a3850358c0450b000⟩,
  ⟨3617849, 0x5010b583042424030948c0450a2090e3c00a001004⟩,
  ⟨3617850, 0x16b22184040c63651c281ac2ca285121c00a009000⟩,
  ⟨3617870, 0x290820c096443032831c1562c503581a4643000⟩,
  ⟨3617878, 0x501231812c0ca0c70358b14412321034c00200900a⟩,
  ⟨3617882, 0x231940410604b031819458a06b190882450b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part095Safe : Family 1 12 odd12Part095 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part096 : List Profile := [
  ⟨3617884, 0x290820c00e0c10258c941561291628c8450f00c⟩,
  ⟨3617894, 0x28085ac10e04b230831c2960a319088240d3000⟩,
  ⟨3617898, 0x280820c2d604b06381948061611b18c84413000⟩,
  ⟨3617900, 0x280810c2d608723083142961611908a1c607000⟩,
  ⟨3617906, 0xb5812c20244304391846ca0c50b08c8450b000⟩,
  ⟨3617908, 0xb5821c0963252308d9418e1410518c84413000⟩,
  ⟨3618839, 0x10308d9405a02b05584a4582321142c0b2015008⟩,
  ⟨3618843, 0x290808c182047016918458a02b1228c0450b000⟩,
  ⟨3618845, 0x11918c1820470168d9425202b1608c8450b000⟩,
  ⟨3618855, 0x61021802c6ca02b05581ac48a2e1142c0b205100a⟩,
  ⟨3618859, 0x948404602501691840562451628c0450b008⟩,
  ⟨3618861, 0x290810c04602d23080940562451808b1450b000⟩,
  ⟨3618862, 0x50102182042d60ab0358a1c642167181c00201500c⟩,
  ⟨3618867, 0x290840408e063016821c70a4411628c0450b000⟩,
  ⟨3618869, 0x21821c24202d1b280945ce4611438c84583000⟩,
  ⟨3618870, 0x8085ac886063023821c6ca3850358c0450b000⟩,
  ⟨3618873, 0x290830408e02d043848470a4411628c0450b000⟩,
  ⟨3618874, 0x2385ac0c6101043910c6ca3850358c0450b000⟩,
  ⟨3618955, 0x948405a08b230832428a02b1228b1440f008⟩,
  ⟨3618963, 0x290822c08e02d013830c28a3850949004607000⟩,
  ⟨3618969, 0x290811c05a08b061809c28a3850949004607000⟩,
  ⟨3618970, 0x2908384116047221830c70a1c90948b0450b000⟩,
  ⟨3618979, 0x290813404a02d045918404e145015859c607000⟩,
  ⟨3618985, 0x290813405a08b230809404e145015859c607000⟩,
  ⟨3618993, 0x80811c05a08b0618d945ce3850948a1c583000⟩,
  ⟨3618994, 0x80811c2d64430458d940d6385064848c50b000⟩,
  ⟨3619000, 0x28085ac08e08b080832470a1c90918a1c6c7000⟩,
  ⟨3675879, 0x29093040c200d02688242960a30f181a44c3024⟩,
  ⟨3677415, 0x29093040c200d026882429628105181a43c7024⟩,
  ⟨3677421, 0x290930409a00d050820c41218914087243c7024⟩,
  ⟨3681517, 0x290820401a04d055809c29602d1438624487024⟩,
  ⟨3681595, 0x290930408e129046832c20202b1118724543000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part096Safe : Family 1 12 odd12Part096 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part097 : List Profile := [
  ⟨3681643, 0x290808498200d06584141c62871508724313024⟩,
  ⟨3681741, 0x290803409a0a104182ac05a2871128624487024⟩,
  ⟨3683565, 0x290820409a00d01380b415614b1438a8c307024⟩,
  ⟨3683757, 0x290930409a007043852c04e2870628c04313024⟩,
  ⟨3684069, 0x290930408600d043852c18e2631048a8c303024⟩,
  ⟨3684141, 0x290930408a0070a5821c2162870628c044c7024⟩,
  ⟨3684589, 0x290930408600d04180940562c10d28794393024⟩,
  ⟨3684715, 0x290930411a04506581ac1c61051128a1c603000⟩,
  ⟨3684813, 0x290813414200d04180b415602b1238b043cb024⟩,
  ⟨3685191, 0x270808401a10b05581ac1960670d3861448f02c⟩,
  ⟨3693018, 0x2608e9409a08d06081b40d614512383945c3000⟩,
  ⟨3693159, 0x260818401a049036842c58e141132869415302c⟩,
  ⟨3693623, 0x260800c74a04304381b40d614b0348a8450701c⟩,
  ⟨3693627, 0x290930410e0490808b1c1ce30506286245c7000⟩,
  ⟨3693659, 0x29093041060c102381ac50218918286945c7000⟩,
  ⟨3693675, 0x2909304106049163831420a189182839c5c7000⟩,
  ⟨3693683, 0x10940474a10103585a418a1a51608b8c313000⟩,
  ⟨3695931, 0x1d293040da0490468b1c2961030318d04487000⟩,
  ⟨3695979, 0x290930458e045032823418a14b1828d042c7000⟩,
  ⟨3696987, 0x290930408e08d070818c2523051128d04387000⟩,
  ⟨3697719, 0x3080240862c701681b42961690158d0454702c⟩,
  ⟨3697723, 0x29093040460c102484a40561c91508d0424f000⟩,
  ⟨3697755, 0x2909304106047163831c3923050828d04313000⟩,
  ⟨3697771, 0x29093041062c7024831420a3051718d842c3000⟩,
  ⟨3697779, 0x290808405a2c70a585a418a1051828d04313000⟩,
  ⟨3697947, 0x290930418204704684a429602b0738a0c543000⟩,
  ⟨3697995, 0x290930408a08d163838c20a0c71828724683000⟩,
  ⟨3698221, 0x290808c9822c702483140560a31718d84487000⟩,
  ⟨3699051, 0x290930408a08d035819418e2250718c14683000⟩,
  ⟨3699767, 0x30810c58e00901681b42d214b18281a464302c⟩,
  ⟨3699771, 0x29093040920c1163821c2963050c4839c2cb000⟩,
  ⟨3699803, 0x10930474a2c7036831c2960650c4839c603000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part097Safe : Family 1 12 odd12Part097 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part098 : List Profile := [
  ⟨3699819, 0x29080849822c7063852c0ca189182839c2cb000⟩,
  ⟨3699827, 0x290808405a2c70a585a418a0651828d04313000⟩,
  ⟨3700269, 0x2808e94142049163852c10e0ab053839c547000⟩,
  ⟨3703735, 0x4c1001823468a04d095809c0ce1230e0c0b2045020⟩,
  ⟨3705715, 0x29086a411a0471a2832c0562270808724443000⟩,
  ⟨3707575, 0x260808400a12b1a288242160630b384944c702c⟩,
  ⟨3707815, 0x270808400a22705381ac04a323013859c3cb02c⟩,
  ⟨3707830, 0x2909304086345046830c4122c30a3891c2c7000⟩,
  ⟨3709291, 0x290800411a0cb0d4889c0d602b071891c447008⟩,
  ⟨3709495, 0x260800c04212b0808c8c0d60a70938b042cf02c⟩,
  ⟨3710043, 0x290930418208302381ac6462470c48a045c3000⟩,
  ⟨3711925, 0x280813411a0ad1a2830c44a0ab143851c207000⟩,
  ⟨3712461, 0x290828408a08d0d48d1450e2270a5839c3c3000⟩,
  ⟨3712791, 0x93840c20ab08580a450e225094829c24b02c⟩,
  ⟨3712839, 0x290808401a02d065852c44e10b0d38614403024⟩,
  ⟨3713339, 0x290930411a04706584a444a02b081851c447000⟩,
  ⟨3713371, 0x290811411a22706586a468a1c9071841450f000⟩,
  ⟨3713387, 0x290823408a0cb1a2889c3521050718a1c393000⟩,
  ⟨3713395, 0x290930408e08d0658d1428e1050e48a1c30b000⟩,
  ⟨3714139, 0x290930408e089031852c68a2870738414547000⟩,
  ⟨3714327, 0x938415a0cb05582340562a503382a4503008⟩,
  ⟨3714331, 0x290838419608d02280b4252227143889440b000⟩,
  ⟨3714333, 0x28082b408a0e1046832c1563451438724543000⟩,
  ⟨3714375, 0x93841560cb0448a940ca1a703381a415302c⟩,
  ⟨3714379, 0x290811419608d08286a468a2270718a1c393000⟩,
  ⟨3714381, 0x28081141420ad0468d1444e0e3143839c44b000⟩,
  ⟨3714382, 0x280811415a0a10468d141c6227143839c44b000⟩,
  ⟨3715309, 0x29093041020050268d1404e2470c088243cb018⟩,
  ⟨3715431, 0x270810c01a08d055832c0d60670d386142cf02c⟩,
  ⟨3715435, 0x290811411a22706380b40ca345191838c44b000⟩,
  ⟨3715437, 0x28082b408a08d1a282ac1961470818a1c44b000⟩,
  ⟨3715438, 0x290930408a08d035831c4121470328894643000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part098Safe : Family 1 12 odd12Part098 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part099 : List Profile := [
  ⟨3715501, 0x280811415a08d1a2832c156147081889450f000⟩,
  ⟨3715533, 0x28082b414204d0468d141561470c0889450f000⟩,
  ⟨3715765, 0x29093040860050618d14646125101891c3cb004⟩,
  ⟨3716005, 0x290930411a04d1a2809428e1030c28a1c48f000⟩,
  ⟨3716020, 0x280823409a0c30568d1444e209112840c28b000⟩,
  ⟨3716187, 0x290808498214b06381ac0ca1891048b0c603000⟩,
  ⟨3716301, 0x280828409a0ad04482ac2963450c08a8c50f000⟩,
  ⟨3716493, 0x29093041420450468d1450e2470a38704587000⟩,
  ⟨3716631, 0x1808498214b095842c64606b101829c48702c⟩,
  ⟨3716871, 0x20940415a06b065842c1562870a3889414f000⟩,
  ⟨3716886, 0x20940415a14b085832c0d6209113829c4c3000⟩,
  ⟨3717175, 0x93040c210109580ac58606b0938b842cf02c⟩,
  ⟨3717179, 0x290808498210103184a450e1c9160849c643000⟩,
  ⟨3717211, 0x29080849820e106380ac3921290938b04643000⟩,
  ⟨3717223, 0x4e1030810c01a0ab0a0869c5820a90d2c0b204901e⟩,
  ⟨3717227, 0x521010930418e06b07180ac582247190c00201101e⟩,
  ⟨3717229, 0x521021930418e345015838c5821c90d2c00200901e⟩,
  ⟨3717230, 0x521260810c18e0e31a28c8c2c22c1123c00200901e⟩,
  ⟨3717235, 0x29080849820c70a08d1424e3230e48414583000⟩,
  ⟨3717238, 0x29093040860890a0831c6461270e484a4603000⟩,
  ⟨3717419, 0x290930408a08d012840c68a1471238a1c587000⟩,
  ⟨3717434, 0x290930411a04506584a4412103112851c447000⟩,
  ⟨3717447, 0x940415a08d05580ac18e06b0a38894643008⟩,
  ⟨3717451, 0x290930408a08d06381ac20a0e31918894603000⟩,
  ⟨3717453, 0x290811411a02d055841468a0c70a38c8c44b000⟩,
  ⟨3717454, 0x290930408a08d035841418e2090a38894643000⟩,
  ⟨3717466, 0x290930408a08d06084a4412147112870c643000⟩,
  ⟨3717475, 0x948498208d01280ac0d61471238b0c447008⟩,
  ⟨3717481, 0x290811411a22708286a468a0c70718c8c393000⟩,
  ⟨3717482, 0x290930408a08d063838c0d61051918894603000⟩,
  ⟨3717490, 0x290930408e08d0658d1428e1051128a1c2c3000⟩,
  ⟨3721563, 0x1d2940408e063163823444e0e10e186945c7000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part099Safe : Family 1 12 odd12Part099 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part100 : List Profile := [
  ⟨3721831, 0x81840da1a90b4850468a2651d0828c34b02c⟩,
  ⟨3722331, 0x1d2930410604703184ac20a3450e48a84703000⟩,
  ⟨3722523, 0x1d283ac1c2045036832c11a2c71138b8c387000⟩,
  ⟨3722571, 0x1d2940408a0cb082823444e2c70a5870c40b000⟩,
  ⟨3723627, 0x2808e9408a0251a282342d21030a3891c587000⟩,
  ⟨3723738, 0x1d2930409a0c104684ac68a2470a387041cb000⟩,
  ⟨3724379, 0x290808498200d03181940d63050718e84587014⟩,
  ⟨3725367, 0x193042020870368b1c09202b1c08b8415302c⟩,
  ⟨3725371, 0x2608e9418208702481ac24206d1618e845c3000⟩,
  ⟨3725403, 0x29093040c604707082240d63051c0891c507000⟩,
  ⟨3725415, 0x30810c01a06d0a085a435206b1828e8434b02c⟩,
  ⟨3725419, 0x290930409202504485040d61051c08c145c7000⟩,
  ⟨3725421, 0x2909304092025044850468a0a31c08c1448f000⟩,
  ⟨3725422, 0x260812414206d0a082b411206b1918e845c3000⟩,
  ⟨3725427, 0x2909304202089024818c0d63230938b8448f000⟩,
  ⟨3725430, 0x2808e9408e06308082242d206b1c08b8448f000⟩,
  ⟨3725643, 0x2808e9408a0cb046841444e2c7071870c5c7000⟩,
  ⟨3725658, 0x1d2940408a08d065889c58e105071870c5c7000⟩,
  ⟨3725863, 0x93040c206d08580a40562c7141859c38b02c⟩,
  ⟨3726359, 0x193040420ad095852c0d602b161849c5c3008⟩,
  ⟨3726363, 0x29093040460c102381ac0562471608e04507000⟩,
  ⟨3726365, 0x260808c1820ad02384ac58e02b0738e845c3000⟩,
  ⟨3726411, 0x52101093040d602b071891c702283160c00200d008⟩,
  ⟨3726419, 0x290930408e063044852c0d61051828e04507000⟩,
  ⟨3726425, 0x260830474a08302384ac58e189073891c5c3000⟩,
  ⟨3726426, 0x290930408e06307082240d63051238e04507000⟩,
  ⟨3727675, 0x1d2940411a04901284a444e1031128484683000⟩,
  ⟨3727707, 0x1d281140da02d070823444e1290638894683000⟩,
  ⟨3727723, 0x1d294040ca0cb1a2823409222707188942c3000⟩,
  ⟨3727731, 0x1d2940411a02502484a444e1030a08894683000⟩,
  ⟨3728475, 0x290808498214b163831c0ca3050738814313000⟩,
  ⟨3728667, 0x1d281141c212b0168234196227094889440b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part100Safe : Family 1 12 odd12Part100 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part101 : List Profile := [
  ⟨3728715, 0x1d2940408a0c7032889c2962c7046839c40b000⟩,
  ⟨3729219, 0x290808405a0cb0a58d1444e10b0c28a1c403000⟩,
  ⟨3729463, 0x3080240862c701684840da3050b48d845c702c⟩,
  ⟨3729467, 0x29080842022c703183ac60a1690e48d0424f000⟩,
  ⟨3729499, 0x290930408e089031838460a1c90948e04507000⟩,
  ⟨3729511, 0x30810c01a06d0a08b1c05a3050b48e8434b02c⟩,
  ⟨3729515, 0x2909304112025024850420a3451828724703000⟩,
  ⟨3729517, 0x280810c15a089012850468a3050b48e04393000⟩,
  ⟨3729518, 0x26082b40da0a104485040923051a28724703000⟩,
  ⟨3729523, 0x2909304112101023818c60a1290e48e04507000⟩,
  ⟨3729526, 0x260822415a101036818c60a0491a28724703000⟩,
  ⟨3729691, 0x290811c1c20eb046889c1962c70158b8c387000⟩,
  ⟨3729739, 0x1d2940408a08d113841418e0e31638724683000⟩,
  ⟨3729747, 0x290930408e08d0a3841458e02b0638724683000⟩,
  ⟨3729753, 0x1d2940408a227046832c1c61051638724507000⟩,
  ⟨3729754, 0x1d2811418208d11386a42560e30e484a4683000⟩,
  ⟨3730455, 0x818415a02d09582ac2962c70158d04547008⟩,
  ⟨3730459, 0x29093040460c102380ac2522a10738e84507000⟩,
  ⟨3730461, 0x11930408e0c105684ac056345150839c743000⟩,
  ⟨3730507, 0x29080849820c7071841458e3050e48624683000⟩,
  ⟨3730515, 0x521260811c18e105015872468a2a11c0c00200900a⟩,
  ⟨3730521, 0x290930408e089063852c20a3051a286241cf000⟩,
  ⟨3730522, 0x290930408e089031838460a1c90948e04507000⟩,
  ⟨3730699, 0x290808c00e045075832c58e2271438814743008⟩,
  ⟨3730707, 0x108e9498200906584ac28e1c91a2861424f008⟩,
  ⟨3730713, 0x1d2940408e0e1065823444e1290e48614507000⟩,
  ⟨3730714, 0x1d2830408e0eb04684ac2962271a2839c30b000⟩,
  ⟨3730755, 0x290808405a1050a5831c0562271638814703000⟩,
  ⟨3730761, 0x2808e9408a105046838c44e0c71638724683000⟩,
  ⟨3730762, 0x1d2940408a08d082831c1c62271638724683000⟩,
  ⟨3736503, 0xb021899c70a1e91e1821414a0630f0c0b2045020⟩,
  ⟨3737319, 0x61021802c70a1e91e1852c4821a1053c0b2051022⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part101Safe : Family 1 12 odd12Part101 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part102 : List Profile := [
  ⟨3737399, 0x423005810c0c23850a58594442125034c0b2051022⟩,
  ⟨3737403, 0x4c121185ac08a14b065842c2ca241092c002009022⟩,
  ⟨3737447, 0x423005810c70a08d133819c04a2210b0c0b2045020⟩,
  ⟨3737454, 0x4c121185ac08a0cb0a582340ca1630b2c002045018⟩,
  ⟨3738427, 0x21185ac08e26706082340563850338724443000⟩,
  ⟨3738519, 0x908c04e26704680ac5ca0a506482a43c302c⟩,
  ⟨3738523, 0x290808c4ce0470138f0c0563850648724443000⟩,
  ⟨3738525, 0x29093040460470138f0c0560c90e4888c48b000⟩,
  ⟨3738939, 0x260908c2d604706082340560671228724447000⟩,
  ⟨3739037, 0x290930404604d0608f0c0562230e48a843c3000⟩,
  ⟨3739065, 0x260908c2d608d026852c0560c9111840c3c3000⟩,
  ⟨3739191, 0x1908c4ce2e5042811c29602b085890454302c⟩,
  ⟨3739195, 0x290811c18226704280ac70a14b1e18904543000⟩,
  ⟨3739293, 0x290811c4ce0c10428f0c0563850a58a84483000⟩,
  ⟨3740343, 0x10802c4ce1e91c288240d61010b3818c3cb02c⟩,
  ⟨3740391, 0x81843d238513388240d616701385043cb02c⟩,
  ⟨3740903, 0x260818484600d026882404e14b0f2878c2c302c⟩,
  ⟨3740909, 0x290930409a00d1e1809c1922091238514303004⟩,
  ⟨3741239, 0x908c70a267043882429610b03184944c302c⟩,
  ⟨3741243, 0x10908c2d62671c2818c29610b1048494483000⟩,
  ⟨3741287, 0x270818408616b0068e142963c310489042c3018⟩,
  ⟨3741299, 0x10908c2d6385133842c0c614b1048494483000⟩,
  ⟨3741302, 0x290810c70a087133852c78620903184944c3000⟩,
  ⟨3741341, 0x290930409a085060882478614b0c389843c7000⟩,
  ⟨3741351, 0x10908c01638513388241460c90a5860c3cb02c⟩,
  ⟨3741365, 0x260908c09a16b04388241920a30a5861c3cb000⟩,
  ⟨3741383, 0x290818498204d03588242960270f1861c3cb000⟩,
  ⟨3741411, 0x290930409a0c9043852c0d6027104861c3cb000⟩,
  ⟨3741413, 0x260908c09a16b043832414614b104879430f000⟩,
  ⟨3741414, 0x290930409a0c9043852c0d6209085898430f000⟩,
  ⟨3741879, 0x260908c0160870808134056025170879415302c⟩,
  ⟨3742263, 0x930484616b015842c10a025014859c5c3014⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part102Safe : Family 1 12 odd12Part102 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part103 : List Profile := [
  ⟨3742267, 0x290808498200b0608f0c412029123861c24b014⟩,
  ⟨3742359, 0x10801484626701388245ca0c9054879424702c⟩,
  ⟨3742363, 0x290930410a04d061851404e3c312388245c3000⟩,
  ⟨3742365, 0x290811c10a2671e180ac70a027064891c28b000⟩,
  ⟨3742775, 0x260800c04242308088245c228112281a415302c⟩,
  ⟨3742779, 0x29093041820870238f0c05614b1408b841cf000⟩,
  ⟨3742877, 0x29093040460470608f0c0561c91408b8448b000⟩,
  ⟨3742887, 0x260818401604d01587a47860a305285942cf02c⟩,
  ⟨3742893, 0x26085ac09a0a10438f0c0561e90a28594393000⟩,
  ⟨3742901, 0x290930409a0871e180ac1920270a287242cb000⟩,
  ⟨3742905, 0x260908c2d604d060821c0561450e48b8424f000⟩,
  ⟨3744669, 0x29081144ce08d1438e141c222506484a4383000⟩,
  ⟨3744693, 0x290813411a26714382ac19222509084a4207000⟩,
  ⟨3746107, 0x260908c2d604706082340560670e4888c48b000⟩,
  ⟨3746205, 0x29081341c208d01680ac1560c90948894447000⟩,
  ⟨3746233, 0x260908c2d604d046840419202b11187243c3000⟩,
  ⟨3746583, 0x180848460ab0338a1c216225016829c48b02c⟩,
  ⟨3746587, 0x290930408e0e1046832c44a02b094888c24b000⟩,
  ⟨3746589, 0x29081141c226704682ac19628711284a424b000⟩,
  ⟨3746617, 0x29081144ce025046840470a287094889424b000⟩,
  ⟨3748077, 0x28085ac09a0a10418f0c1562470c08a1c603000⟩,
  ⟨3748509, 0x290930409a085061809c4122471e18514603000⟩,
  ⟨3748533, 0x28085ac09a08505583242022871e1891c30f000⟩,
  ⟨3748581, 0x26085ac09a00d0f4809448e3c3051850450f004⟩,
  ⟨3749943, 0x10908c0161010318a1c05a2e5170849c2cf02c⟩,
  ⟨3749947, 0x26085ac846047080818c10e2870e48c84607000⟩,
  ⟨3750045, 0x2909304046047061809c3921291438c84607000⟩,
  ⟨3750061, 0x280810c2d608701580947863850a28724603000⟩,
  ⟨3750069, 0x26085ac84604d043840404a02b0e48c043cb000⟩,
  ⟨3750073, 0x26085ac84604d060821c0561c90a28c0424f000⟩,
  ⟨3750423, 0x818484628708582ac05a0291238b0414f02c⟩,
  ⟨3750427, 0x290838408e063042899c50e3851238f0c583000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part103Safe : Family 1 12 odd12Part103 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part104 : List Profile := [
  ⟨3750429, 0x29093041820470428a1c0523c31238b0430f000⟩,
  ⟨3750445, 0x21908c98216b043809450e0290e4861c607000⟩,
  ⟨3750453, 0x280810c2d60870128a1c2423851e18724603000⟩,
  ⟨3750457, 0x260908c18216b023821c50e1210e48c84607000⟩,
  ⟨3753275, 0x21185ac1d608d0228c142d214b065840c2cb000⟩,
  ⟨3753323, 0x260908c2d6049065819411a3050a585942c3000⟩,
  ⟨3753771, 0x290811429608d06583ac2062c718285a42cb000⟩,
  ⟨3753827, 0x1d2930411a0cb024852c0ca2c7036861c38b000⟩,
  ⟨3753834, 0x1d2940408a0cb046852c0ca2c70b487142cb000⟩,
  ⟨3755063, 0x260818401606d182828c0923c309089145c702c⟩,
  ⟨3755067, 0x290808c1820eb0248e1478602b0e48a842cb000⟩,
  ⟨3755291, 0x29093041820470468b1c0ce02b0e48914507000⟩,
  ⟨3755559, 0x3093042d606d0a581241463c3182891430f000⟩,
  ⟨3755563, 0x290808c18a0eb024842c0563851638b8c38b000⟩,
  ⟨3755565, 0x290808c0920eb0628f0c0563850518b8c543000⟩,
  ⟨3755566, 0x1d282040da14b075812470a2c7085861c38b000⟩,
  ⟨3755662, 0x1d2820498204d036842c14a2c70e4861c3c7000⟩,
  ⟨3756647, 0x8184846169133842c4ca1670a185844c702c⟩,
  ⟨3756774, 0x308e9498204d0f4891c28606b083861c3cb000⟩,
  ⟨3758135, 0x260818401610103681240563c3170891415302c⟩,
  ⟨3758139, 0x28085ac1820870238e142423c30e48c14507000⟩,
  ⟨3758262, 0x1d2940409a08709083240d61070b48b8c24f000⟩,
  ⟨3758631, 0x280810c2d602504380a47861690158b8c38b000⟩,
  ⟨3758635, 0x260908c09216b085809410e0290158b8c38b000⟩,
  ⟨3758637, 0x280810c74a0870128f0c2d20290e4861c583000⟩,
  ⟨3758638, 0x4c105081242d606d1e1861c60a1c9122c00200900a⟩,
  ⟨3758734, 0x408e9498204d211842c28a2470c3880c38b000⟩,
  ⟨3760443, 0x290930408a08d012840460a1291128d042c7000⟩,
  ⟨3760475, 0x1d2803408a4230168e1418e0e30328894607004⟩,
  ⟨3760491, 0x1d29304846045012819411a0671128d042c7000⟩,
  ⟨3760499, 0x290930411a049012840c2821291128c14683000⟩,
  ⟨3762231, 0x30802420202d03680ac0922c71728b8c60702c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part104Safe : Family 1 12 odd12Part104 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part105 : List Profile := [
  ⟨3762235, 0x1185ac9820c102481b40561c90948d04607000⟩,
  ⟨3762459, 0x1d2830484604707582340ce3851718614387000⟩,
  ⟨3762733, 0x290808c9820490128b1c2163050e4891430f000⟩,
  ⟨3762955, 0x290808c9820450658b1c2161c91008c14507000⟩,
  ⟨3764279, 0x30810c01602d09081b470a2871b1859c60302c⟩,
  ⟨3764283, 0x1093042d606308081b40d62871238d04607000⟩,
  ⟨3764315, 0x1094840c600d0168e1458e0e31238a1c607008⟩,
  ⟨3764327, 0x30810c01a14103680b458e169182859c6c302c⟩,
  ⟨3764331, 0x1094042d600d1c2831c2c20e31e1891c60b008⟩,
  ⟨3764333, 0x2808e941060a10248b1c1561611238d04607000⟩,
  ⟨3764334, 0x26085ac10642305081242c22471048d04607000⟩,
  ⟨3764339, 0x1093042d6101211831c4121611238d04607000⟩,
  ⟨3764342, 0x280818408616b0a088242d206b1238d04607000⟩,
  ⟨3764444, 0x2608e9410604d211830c20e2470d08c043cb000⟩,
  ⟨3764460, 0x280820c2d60a1026891c3023c310485a4603000⟩,
  ⟨3764781, 0x11940409216b012828c70a2471e1861c60b000⟩,
  ⟨3764807, 0x20940474a0c7123842c70a143163861c38b000⟩,
  ⟨3764837, 0x2194042d600d012891c2d20291e1858460b004⟩,
  ⟨3764964, 0x2608e9409a00d12387a418e1430838f0c303004⟩,
  ⟨3768759, 0x260802c7c208d0268d142560a3090878419302c⟩,
  ⟨3768795, 0x290930401a04d1f08224786065064838c303014⟩,
  ⟨3769015, 0x5810c7c2385042899c3d20251e1829424702c⟩,
  ⟨3769063, 0x81847c21e91c28f0c352065052868414f02c⟩,
  ⟨3769143, 0x5810c7c212b133889c10a0631e180a440302c⟩,
  ⟨3769191, 0x908c7c222704686a404a029051888414f02c⟩,
  ⟨3769203, 0x10908c2d63e1065899c44e10b0a088042c7000⟩,
  ⟨3769239, 0x28f8404e04d13382142563c3113818c3c302c⟩,
  ⟨3769255, 0x260908c15a3e1026823404e0c9052861c383000⟩,
  ⟨3769267, 0x290930409a3e1046809c68a0250a3848c2c7000⟩,
  ⟨3769269, 0x290930409a08d1f08d14192027052848c383000⟩,
  ⟨3769270, 0x26085ac09a3e10468d143d20c3052840c403000⟩,
  ⟨3769757, 0x260813415a08d1f084ac1c234506487041cb000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part105Safe : Family 1 12 odd12Part105 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part106 : List Profile := [
  ⟨3769799, 0x260908c15a04d1f0809c11a0a5064860440b000⟩,
  ⟨3769803, 0x290930401a3e1022832c1120651e1851c383014⟩,
  ⟨3769805, 0x26082b48460451f0809c11a0c9052839c40b000⟩,
  ⟨3769806, 0x211828415a04d0d48f8411a2270528814303000⟩,
  ⟨3770055, 0x260908c15a04d1f0832411210b052860440b000⟩,
  ⟨3770135, 0x908c7c20851c2899c0c610b130819c40302c⟩,
  ⟨3770183, 0x41260908c15a0cb1f0851c4c2189102c00201100e⟩,
  ⟨3770683, 0x290930408e0c10468f8468a2450a38394387000⟩,
  ⟨3770935, 0x10930401612b0808f840c6345122849c24b02c⟩,
  ⟨3771159, 0x301084ac05610b1138d14052201054c0b2051016⟩,
  ⟨3771187, 0xb5930408e08d1f0818c256345081851c48b000⟩,
  ⟨3771671, 0x930415a423015823419614b1508814387008⟩,
  ⟨3771675, 0x290930418204704680ac68a1471228724503000⟩,
  ⟨3771677, 0x26082b408e42307082340560cb1508724447000⟩,
  ⟨3771927, 0x1908c08e085172899c29602b0858a8448302c⟩,
  ⟨3772599, 0x26081840161e9026882468a0a309087942cf02c⟩,
  ⟨3772635, 0x290930409a0890648d140ca2090a28f04303000⟩,
  ⟨3772647, 0x1080143d238501286a47c234503287942c302c⟩,
  ⟨3772653, 0x290930409a0c91a28224146141104891c3cb000⟩,
  ⟨3772983, 0x10802c2561011338e140c62091e184942cf02c⟩,
  ⟨3773079, 0x10800c4ce1e9104809c70a06b0528f0424702c⟩,
  ⟨3773095, 0x29093040860c904381ac28a1871918f04407000⟩,
  ⟨3773107, 0x26085ac846101043813404a3e1092861c3cb000⟩,
  ⟨3773109, 0x260810c84616b04380946461450928f0430f000⟩,
  ⟨3773110, 0x29093040860870618d146461451018f0424b000⟩,
  ⟨3773531, 0x52104186a401a0631c281940d62091e0c00a031014⟩,
  ⟨3773597, 0x260801c09a0ad01384ac192345104852c313004⟩,
  ⟨3773639, 0x290930409a0890648f840ca1450c08f0c40b000⟩,
  ⟨3773643, 0x290930409a0c904481947c2145035862440b000⟩,
  ⟨3773645, 0x260828415a04d04487a47c23c30c0851440b000⟩,
  ⟨3773646, 0x290930409a08906481947c21451e1860440b000⟩,
  ⟨3773657, 0x290930409a08906483847c23450c18794343000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part106Safe : Family 1 12 odd12Part106 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part107 : List Profile := [
  ⟨3773660, 0x260813415a08907084ac1923e11a28624343000⟩,
  ⟨3773975, 0x180849824230a58824216125120898c14f02c⟩,
  ⟨3774087, 0x30930415a1e902681ac04e3e10a28814313000⟩,
  ⟨3774101, 0x260821409a0ad061809c7c21e91e1851440b000⟩,
  ⟨3774519, 0x93040c210109580ac0d62e10938b0c2cf02c⟩,
  ⟨3774523, 0x26085ac18212b023821c24206b1708c8c783000⟩,
  ⟨3774999, 0x1808498212b085882405206b160891c14f02c⟩,
  ⟨3775015, 0x20930484600b05680940560a30148b84783014⟩,
  ⟨3775027, 0x26085ac256047043818c2163451f080a424b000⟩,
  ⟨3775029, 0x2193042d612b04380947863e1014861c24b000⟩,
  ⟨3775030, 0x2384042d612b031821c4ce3851e18f8424b000⟩,
  ⟨3775511, 0x180849820ad095852c05606b1708b0c24f008⟩,
  ⟨3775515, 0x29093040460c102381ac7c22811228b84313000⟩,
  ⟨3775517, 0x260808c15a0c1211811c3122811f08b841cf000⟩,
  ⟨3776749, 0x28082b409a0890558d14192141143828c783000⟩,
  ⟨3776823, 0x2180242560ab1f080b411a0cb1a286140cf02c⟩,
  ⟨3776827, 0x28080242d60451c2809468a287081851c783004⟩,
  ⟨3776859, 0x290811405a0cb032823444e0e31a28a1c44b000⟩,
  ⟨3776871, 0x10908c01a0ab06585040ca02d0d3889460702c⟩,
  ⟨3776875, 0x28081142d60cb0328f8468a08d113838c2c7000⟩,
  ⟨3776877, 0x280810c15a0cb1f08d1411a227071858c30b000⟩,
  ⟨3776878, 0x28081142d60cb1f08d141c6065046889c2c7000⟩,
  ⟨3776883, 0x10948470a025016819468a2870a38f0430b000⟩,
  ⟨3776925, 0x2682b405a0c10468f841563450f4829430b000⟩,
  ⟨3776941, 0x290811411a3e10168d141960a5113878404f000⟩,
  ⟨3776949, 0x26081342d608d1f0830c68a1e9052840c3c3000⟩,
  ⟨3776953, 0x26081342d608d1f084ac68a0c908184843c3000⟩,
  ⟨3776973, 0x56930409a0a11f08d1411a1e90528614383000⟩,
  ⟨3776985, 0x29081341c208d1f086a468a2270638704247000⟩,
  ⟨3777205, 0x260813410a0ad0128a1c3d20270908d14783000⟩,
  ⟨3777253, 0x56940409a0891f083241560a31e1829430f000⟩,
  ⟨3777303, 0x1080242560ab1f080b419610b0c28d140cf02c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part107Safe : Family 1 12 odd12Part107 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part108 : List Profile := [
  ⟨3777333, 0x2182b419608d1f082ac25602d0a38d1430b000⟩,
  ⟨3777351, 0x20908c15a02d06582ac2162870a3889430f000⟩,
  ⟨3777363, 0x29080849823e1014831c2163450c2880424b000⟩,
  ⟨3777381, 0x21908c15a4c106582347c21470c3858c347000⟩,
  ⟨3777393, 0x4c121185ac1963e1085850c30e125110c00a001004⟩,
  ⟨3777429, 0x26908c15a0270468f8405a0ab064829430f000⟩,
  ⟨3777445, 0x211813415a08d1f080b41920ab052809c30f000⟩,
  ⟨3777457, 0x290930409a08d1f0830c04e3450a38704443000⟩,
  ⟨3777460, 0x26081342d608d1f0830c3d2345052840c403000⟩,
  ⟨3778615, 0x10802c20212b016818c1563e11a28c0c48b02c⟩,
  ⟨3778619, 0xb5930404604706084ac0563450e48914607000⟩,
  ⟨3778839, 0x938415a0ab046832c68a1850338a1c153008⟩,
  ⟨3778843, 0x290811c1c202d046818c68a227143889448b000⟩,
  ⟨3778845, 0x2382b418202d04684ac28e3451f08e1430b000⟩,
  ⟨3778859, 0x260908c2d604501282342063e10a38914447000⟩,
  ⟨3778867, 0x26085ac08e423046818c7c21030a38914447000⟩,
  ⟨3778873, 0x260811c2d60c121182340561471228724447000⟩,
  ⟨3778874, 0x280811c2d608d080818c68a227143872448b000⟩,
  ⟨3780663, 0x30810c01612b01684841563e11818c8425302c⟩,
  ⟨3780667, 0x1085ac05a06308084ac70a2091808f0c48f000⟩,
  ⟨3780699, 0x29080840c61a91c2838c0ca06b1e08c0450f000⟩,
  ⟨3780711, 0x290810c2820c7016822470a2091e18c0448f000⟩,
  ⟨3780715, 0x1094042d60c71c281941c61611e18f84603000⟩,
  ⟨3780717, 0x290810c98208906385847860e3191891c603000⟩,
  ⟨3780718, 0x290810c9820c7044838c2c23c31918c0448f000⟩,
  ⟨3780723, 0x1093042d602509585040ca3e10358c0c643000⟩,
  ⟨3780726, 0x290810c9820890a0831c41206b1818c8448f000⟩,
  ⟨3780765, 0x11813405a0ad06182ac04e3e10958d14607000⟩,
  ⟨3780781, 0x290930404600b0268094146345143891c60700c⟩,
  ⟨3780789, 0x26085ac09a025043828c2423e10958d14607000⟩,
  ⟨3780793, 0x521016809470a0271a28f8428a123181c002005004⟩,
  ⟨3780813, 0x56930414204d04487a43023451f0838c3cb000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part108Safe : Family 1 12 odd12Part108 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part109 : List Profile := [
  ⟨3780825, 0x290930409a089070832468a1230d08f0450f000⟩,
  ⟨3780828, 0x280813415a08907082ac3020c91a28f0450f000⟩,
  ⟨3780837, 0x28082b409a08905583242820a31a28f843cb000⟩,
  ⟨3780841, 0x290930409a087064809c2823451f086843cb000⟩,
  ⟨3780844, 0x290810c9820890648f0c3022471048514643000⟩,
  ⟨3781143, 0x10930401212b0318f8421602910181ac60302c⟩,
  ⟨3781173, 0x2193042d6025095821c2423e11e18494643000⟩,
  ⟨3781269, 0x280821415a04d06182ac04e3e10a28d14607000⟩,
  ⟨3781285, 0x290810c10e02d0648f8470a1451e1861c407000⟩,
  ⟨3781297, 0x26085ac84604d012821c7c2145085861c24b000⟩,
  ⟨3781300, 0x28085ac09a0c3055821c1463e10a28d14607000⟩,
  ⟨3782679, 0x103084ac05a0ab0158b0c2523c1170c0b2015008⟩,
  ⟨3782683, 0x29080841c20630168e1450e2c11a2891c24f000⟩,
  ⟨3782685, 0x11930418204705684ac0562c11e18724643000⟩,
  ⟨3782695, 0x430b5908c04a02d0438a1c70a3011e0c00201500c⟩,
  ⟨3782699, 0x521011802c04a02d1c28a1c786247180c00a01100c⟩,
  ⟨3782701, 0x290810c04600b01680947862871c28c0448f00c⟩,
  ⟨3782702, 0x50102182042d60ab14381ac606247190c00201500c⟩,
  ⟨3782707, 0x8085ac08e06301684ac10e3851f08f0c603000⟩,
  ⟨3782709, 0x2185ac84612101280b410e2871c28c04783000⟩,
  ⟨3782710, 0x26085ac202047031908c10e2870e48c84607000⟩,
  ⟨3782713, 0x6085ac08e02d095821c2423851e18f84603000⟩,
  ⟨3782714, 0x26085ac08e063080908c10e2870e48c84607000⟩,
  ⟨3785019, 0xb583ac08a08d0128d147c238508184ac28f000⟩,
  ⟨3785051, 0x3a502284ac3520cb0328d1444e0e31e0c00200900e⟩,
  ⟨3785067, 0x29081241960651f086a468a08d113838c2c3000⟩,
  ⟨3785075, 0x290812404a0650d482347c23851a2851c2c3000⟩,
  ⟨3785178, 0x1d2930409a0890958d140ca0e30648f04303000⟩,
  ⟨3785319, 0x2808e940920251c282242820651a28714783000⟩,
  ⟨3785446, 0x1d2930409a06d06482240ca0a51a28f04303000⟩,
  ⟨3785571, 0x29093040920cb04681947c23450b0851c347000⟩,
  ⟨3785819, 0x10948498200d031819460a2c7071839c783014⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part109Safe : Family 1 12 odd12Part109 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part110 : List Profile := [
  ⟨3786011, 0x1d283041d60450958b1c11a2270a588141cf000⟩,
  ⟨3786059, 0x290930400e04506581947c22c7046851c40b014⟩,
  ⟨3786186, 0x1d2803408a42306583ac11a1070a5889c383014⟩,
  ⟨3786563, 0x108e949820cb036852c58e10b0e2890430f000⟩,
  ⟨3786807, 0x26081840161210368c141460491a2891474302c⟩,
  ⟨3786811, 0x1085ac1d610103181b460a3450b48724703000⟩,
  ⟨3787035, 0x290811c1c20eb0318b1c11a3851828724507000⟩,
  ⟨3787303, 0x3093040860ad03680a458e02b0e28a0c783000⟩,
  ⟨3787799, 0x30109304256305163852c48a205034c0b201100e⟩,
  ⟨3787803, 0x290808c1820470758e140562a10e48f0c507000⟩,
  ⟨3787805, 0x11930408e0c1056908c0562a10738a0c783000⟩,
  ⟨3788043, 0x1d2808c00e04507581b41962c71138a0c783008⟩,
  ⟨3788051, 0x10800ca424c116380ac28e2450e18b8c24f008⟩,
  ⟨3788057, 0x290830408e0eb0468e142963050728d14387000⟩,
  ⟨3788058, 0x1d2811c1c20eb21182340c6227140839c5c7000⟩,
  ⟨3788295, 0x81849820ad03680a40562a11e18724507008⟩,
  ⟨3788855, 0x260818401612103681241463451828e042cf02c⟩,
  ⟨3788859, 0x4c10b581240c61010368d1460a2471c0c00200900e⟩,
  ⟨3788891, 0x10948401a0630d48e140d60650718c14783014⟩,
  ⟨3788903, 0x2909304282049012828c1123451828e0448f000⟩,
  ⟨3788907, 0x280812410616b0128e140ca1611a28c14783000⟩,
  ⟨3788909, 0x29093040920250a0828c1123451828e0448f000⟩,
  ⟨3788910, 0x29093040920a1071822468a1611828e0448f000⟩,
  ⟨3788915, 0x2909304202049012822468a3050b0891c703000⟩,
  ⟨3788918, 0x30930409216b03685041463451828e0448f000⟩,
  ⟨3788982, 0x26085ac09a087051832468a20909084ac783000⟩,
  ⟨3789006, 0x290930409a0c904486040ca3450a28824783000⟩,
  ⟨3789014, 0x2608e9409a08903681941921451a28604783000⟩,
  ⟨3789018, 0x2608e9409a08906481b428a0651a28604783000⟩,
  ⟨3789020, 0x2608e9409a08907084ac1923450d0848c783000⟩,
  ⟨3789030, 0x290930409a0c90a0822468a0651f086843cb000⟩,
  ⟨3789036, 0x290930409a0c90448d142820a3104891c3cb000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part110Safe : Family 1 12 odd12Part110 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part111 : List Profile := [
  ⟨3789351, 0x290930409202504380a42161871638f8438b000⟩,
  ⟨3789478, 0x260810c10e06d0b5832428a06b0c38f84703000⟩,
  ⟨3790871, 0x3010930425602b0358b84586127123c0b2015008⟩,
  ⟨3790875, 0x290808c1820470758e140562c11e18724507000⟩,
  ⟨3790877, 0x290808c08e0c107580ac70a3c31608a0c393000⟩,
  ⟨3790887, 0x4c121185ac04a04905180ac5c2381123c00200900a⟩,
  ⟨3790891, 0x290808c98200b02480940d602b1708e0448f008⟩,
  ⟨3790893, 0x1193048460490b5809414602b1708f0448b000⟩,
  ⟨3790894, 0x4c105081242d606d04381ac5c23e11c0c00201500c⟩,
  ⟨3790899, 0x26084042d608703181240da06b1708f84703000⟩,
  ⟨3790901, 0x280821c2d604901284841463851e18b847c3000⟩,
  ⟨3790902, 0x26084040c616b024821c0da06b1708f84703000⟩,
  ⟨3790905, 0x280830474a049043848458e3850e48b8424f000⟩,
  ⟨3790906, 0x28085ac092063080821c70a3c310487245c3000⟩,
  ⟨3791367, 0x81849820ad03680a40563c31418724583008⟩,
  ⟨3791395, 0x2909304092087012842c0d60290c38f84583000⟩,
  ⟨3791397, 0x2909304092025043828c0523c30c38f84583000⟩,
  ⟨3791398, 0x6126081240da16b035861c60a2471c0c002015008⟩,
  ⟨3802039, 0x4e1001900c11a04d013819c14e2210e0c0b2049022⟩,
  ⟨3802855, 0x463280818409614b08589043461c7053c002045024⟩,
  ⟨3802935, 0x12608a9c11a14b0318984212201092c0b2049022⟩,
  ⟨3802939, 0x521260811411a14b06584244c2201092c002045024⟩,
  ⟨3802983, 0x521260812c11a0cb0a5868c212161120c002045024⟩,
  ⟨3802990, 0x521260812c11a0cb0a583942122010b1c002045024⟩,
  ⟨3803611, 0x290800c982083025809c0561c9111869424f024⟩,
  ⟨3803963, 0x521260811c11a0cb015819c2121c9110c002049016⟩,
  ⟨3804019, 0x290808498200d06580ac2160670d18724443024⟩,
  ⟨3804055, 0x270800445240301382340560cb052878424b024⟩,
  ⟨3804059, 0x280800c452403046811c04e02b0148494443024⟩,
  ⟨3804061, 0x280801410204d114900c056027092849c443024⟩,
  ⟨3804391, 0x46328081840960a501380ac2ca1a50e4c00204901e⟩,
  ⟨3804397, 0x463280812c1060a10158a042ca1a50e4c00204901e⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part111Safe : Family 1 12 odd12Part111 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part112 : List Profile := [
  ⟨3804475, 0x521260823408e02b065819c2122810e4c002049012⟩,
  ⟨3804523, 0x290930401a04b046831420a02b0a58a0438f024⟩,
  ⟨3804573, 0x280808c45204d003830480602b0f1849c503024⟩,
  ⟨3804601, 0x290930411a04d003830429602b150888c3c3024⟩,
  ⟨3804615, 0x290930401a08d025832c0560270a58784387024⟩,
  ⟨3804619, 0x290930401a08d025832c2960270158784387024⟩,
  ⟨3804621, 0x290930401a04b04680ac1960270a58784387024⟩,
  ⟨3804622, 0x521260812c11a0cb0a584141ca2230e0c002045024⟩,
  ⟨3804727, 0x2319384006021015852c2162a1120859438f024⟩,
  ⟨3804731, 0x10918ca02003015852c216241150859438f024⟩,
  ⟨3804775, 0x23194040c200d02580ac29610b120868c38f024⟩,
  ⟨3804782, 0x463280812c1060a1140862434a1650e4c002045024⟩,
  ⟨3804787, 0x231940401a04b04280ac29610b0628a0434b024⟩,
  ⟨3804790, 0x463280812c10a0630a5842c34a2810b2c002045024⟩,
  ⟨3804829, 0x4632808134182085015852c24e1e3140c00204901a⟩,
  ⟨3804871, 0x2318184a0200d02580ac21614b0d1871c483024⟩,
  ⟨3804878, 0x463280820409610b0a5829c3462410e3c002045024⟩,
  ⟨3804892, 0x46328081341820850a5829c542127120c002045024⟩,
  ⟨3806055, 0x280818445204b20185040d6209131842c443000⟩,
  ⟨3806775, 0x2319384006021104852c2160a71318494483024⟩,
  ⟨3806779, 0x2123194040c606b104842c4c2029123c002035018⟩,
  ⟨3806823, 0x23194040c204b03580a441210b130829c48f000⟩,
  ⟨3806835, 0x231940401a04b035818c216209014898448f004⟩,
  ⟨3806838, 0x23194040c204b0358824296263085890414f000⟩,
  ⟨3806947, 0x463280803409606b10480a448e2610c4c01200d008⟩,
  ⟨3807015, 0x2909304086067035832c11a209053898448f000⟩,
  ⟨3807019, 0x290930408a067084823419606b104891c4c3000⟩,
  ⟨3807021, 0x463003828464a2a70a5821c4120a7130c00a049018⟩,
  ⟨3807022, 0x290930408a067046832c0d6209084891c4c3000⟩,
  ⟨3807030, 0x2909304086209065819c11a06b130829c48f000⟩,
  ⟨3807034, 0x290930408a08d065819c41206b084891c4c3000⟩,
  ⟨3807451, 0x231940410604d035830c04e209170891c50b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part112Safe : Family 1 12 odd12Part112 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part113 : List Profile := [
  ⟨3807595, 0x231940419608302581ac4120e50848a1448f000⟩,
  ⟨3807691, 0x231940419608d025809c05606b071891c447000⟩,
  ⟨3807706, 0x231940409a08d06081ac1ca2090a2891c5c3000⟩,
  ⟨3807799, 0x270800c086087201848441206b1318a145c302c⟩,
  ⟨3807803, 0x23194040460c102381ac056263170891c50b000⟩,
  ⟨3807847, 0x23194040c204301580a40d6285170880c48f000⟩,
  ⟨3807859, 0x2318084a0206308081ac4122631428b8448f000⟩,
  ⟨3807862, 0x23194040c204b08088240d6263142829c48f000⟩,
  ⟨3807899, 0x231940404604d06181ac04e2471048b8450b000⟩,
  ⟨3807955, 0x2318084a020c30a281ac2162091238b844c7000⟩,
  ⟨3808043, 0x231940404604506581ac216209160891c447000⟩,
  ⟨3808058, 0x231940408a0cb04684040d62091238b04447000⟩,
  ⟨3808071, 0x23194040c202b02581ac28610b131891c447000⟩,
  ⟨3808099, 0x10918ca0202b01281ac05210b160891c447000⟩,
  ⟨3808114, 0x2319404096063046840441206b131891c447000⟩,
  ⟨3808139, 0x231940408a0cb04681ac2122091238514583000⟩,
  ⟨3808154, 0x231940409a08d06181ac212145104891c583000⟩,
  ⟨3808311, 0x18a9c202087192900c05606b0238a045c302c⟩,
  ⟨3808315, 0x231830410e2a70238c940d602b0a58a045c3000⟩,
  ⟨3808347, 0x290820c1820472018c940d602b1408b8434b000⟩,
  ⟨3808359, 0x231810c54e325062821c05614b0358a045c3000⟩,
  ⟨3808363, 0x231808454e32506281ac0561050a58a045c3000⟩,
  ⟨3808365, 0x231940401a08302582845022090c48694393024⟩,
  ⟨3808366, 0x2319404086081104852c0d62810c48b8434b000⟩,
  ⟨3808371, 0x10918c54e06b192818c2962090828a045c3000⟩,
  ⟨3808374, 0x231810c54e08719288240c606b0a58a045c3000⟩,
  ⟨3808441, 0x290801c04604d0608c948062091708a04307024⟩,
  ⟨3808459, 0x463280813404e02b035838c5c2247142c00200d004⟩,
  ⟨3808473, 0x231940401a0c104181340562471608a14343024⟩,
  ⟨3808483, 0x290813418a325201821c04e06b0a280ac5c3000⟩,
  ⟨3808489, 0x2318034096325153809c10e0c50158514393024⟩,
  ⟨3808555, 0x231940408a0cb04684240ce209035891c503000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part113Safe : Family 1 12 odd12Part113 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part114 : List Profile := [
  ⟨3808570, 0x231940408a08d080832c41206b1238b04447000⟩,
  ⟨3808651, 0x231940408a0cb046809c41206b033891c447000⟩,
  ⟨3808675, 0x231940409a08d015831429606b0848a043c7000⟩,
  ⟨3808681, 0x231940408a007043832c2960271048b8450b024⟩,
  ⟨3808696, 0x231940409a007043830c2961091048b0450b024⟩,
  ⟨3810541, 0x290820401a04d0138a1c29602d0558624487024⟩,
  ⟨3810615, 0x8a9c50e08d09480b4156225084819c0c702c⟩,
  ⟨3810619, 0x231823454e0450948a1c05a0c511284240cf000⟩,
  ⟨3810663, 0x290810401a0cb01682ac0ca225143819c313024⟩,
  ⟨3810667, 0x23180341062a7022819418a02d1438894547024⟩,
  ⟨3810669, 0x290810c01a08314382ac19602d112890c313024⟩,
  ⟨3810670, 0x290930401a0430418a1c18a225121862438f024⟩,
  ⟨3810733, 0x231940404604d003828450e2250c4890c2cb024⟩,
  ⟨3810765, 0x290803410604b201809c19602d14386243c3024⟩,
  ⟨3811565, 0x521006812c80602701280ac05a1a5052c01204901e⟩,
  ⟨3811643, 0x290823408e129201832c05a067143842430b000⟩,
  ⟨3811675, 0x290823409602d201832c2520e30848a1c30b000⟩,
  ⟨3811691, 0x290803411a04b065900c05a0e30828a1c30b024⟩,
  ⟨3811699, 0x290823408e40306580b4252067084861450f000⟩,
  ⟨3811741, 0x290801410204d01684a4806287084849c30b018⟩,
  ⟨3811769, 0x463280823419612908080ac44a2230e0c002005018⟩,
  ⟨3811789, 0x290812c01a08d065900c05a02701582943c3024⟩,
  ⟨3811801, 0x231940409608d0658384252225015888c383000⟩,
  ⟨3812407, 0x818454e101094900c50e02d15085940d302c⟩,
  ⟨3812411, 0x10918c1822a709480b405614b1408594547000⟩,
  ⟨3812443, 0x231803408e0c115380b405614b0948a04547004⟩,
  ⟨3812455, 0x290818401a0430a580b415602b1408694547024⟩,
  ⟨3812459, 0x10918c01a2a706280b420a14b0158a04547024⟩,
  ⟨3812461, 0x290810c10200d01582ac29602d1408694547024⟩,
  ⟨3812462, 0x231940401a0430408a1c1c62a10c48694393024⟩,
  ⟨3812467, 0x10918c01a2a7016852c2522870318a8424f008⟩,
  ⟨3812470, 0x23194040c20430a584a450e2a10b2871c313000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part114Safe : Family 1 12 odd12Part114 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part115 : List Profile := [
  ⟨3812525, 0x231940410204d003809c50e14b0c48594487024⟩,
  ⟨3812557, 0x290820401a04d01382ac05a14b0c48a1c487024⟩,
  ⟨3812581, 0x52102180342960ab01680ac5022a30d2c012049006⟩,
  ⟨3812585, 0x290803410604d201831420a02d1438624543024⟩,
  ⟨3812588, 0x231940410200d0268a1c2961050c48a84343024⟩,
  ⟨3812631, 0x8a9c212129055823405a14b0318a1c54302c⟩,
  ⟨3812635, 0x290811c1c2129046900c19602d015888c543000⟩,
  ⟨3812637, 0x290811c1c208d094832c0564030168a84447000⟩,
  ⟨3812651, 0x918c11a2a7062852c21202b016890c503024⟩,
  ⟨3812659, 0x231940408e08d094832c0560670818894447000⟩,
  ⟨3812665, 0x231940408e08d094832c05614b150840c447000⟩,
  ⟨3812666, 0x290930411a045094832c50e067112840c2cb000⟩,
  ⟨3812679, 0x290810401a0ab06580b42961051438624543024⟩,
  ⟨3812683, 0x290808401a403065838c05a1051438624543024⟩,
  ⟨3812685, 0x290820c01a0a102582ac05a2870c4869444b024⟩,
  ⟨3812686, 0x290930410200d022838c20a2871128a8c38f024⟩,
  ⟨3812707, 0x10918c01a2a706280b420a0671128a1c313024⟩,
  ⟨3812713, 0x231820c01a04b153831420a02d1128a1c313024⟩,
  ⟨3812714, 0x290930410600d022831420a2871128a8c38f024⟩,
  ⟨3812749, 0x2319404046045003832c2122870f08a8c44b024⟩,
  ⟨3812777, 0x231940411a045003852c196027143890c2cb024⟩,
  ⟨3812805, 0x290803411a04b06582ac29602d0828a1c30b024⟩,
  ⟨3812809, 0x290820c01a04b201832c04e02d14386243c3024⟩,
  ⟨3812812, 0x29093041060a1006811450e225151878438f024⟩,
  ⟨3813735, 0x28088a40960cb0a0823415606b112819450f000⟩,
  ⟨3813739, 0x231940408a0cb04681ac0ca0e31128a1c603000⟩,
  ⟨3813741, 0x290930401a04b043832c282225104840c50b024⟩,
  ⟨3813742, 0x28088a40960cb04681ac156141112819450f000⟩,
  ⟨3814455, 0x30218a9c80628704381ac242165151c0b2051016⟩,
  ⟨3814459, 0x212318a9c05a287062852c2523010c4c002011016⟩,
  ⟨3814491, 0x463280812c0c614b03588240ca321142c002009016⟩,
  ⟨3814503, 0x463280812c29606b06381944123210c4c002009016⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part115Safe : Family 1 12 odd12Part115 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part116 : List Profile := [
  ⟨3814507, 0x521025900c18e06519281ac282209190c002009016⟩,
  ⟨3814509, 0x521021821c806141016831c412321151c002049016⟩,
  ⟨3814510, 0x463280812c29606b06381944123210c4c002009016⟩,
  ⟨3814515, 0x463280812c0d614b104818c0ca321142c002009016⟩,
  ⟨3814518, 0x463153812c64a06b0a5818c50e0650b2c002009016⟩,
  ⟨3814633, 0x231940401a027026821c18e14b1048604547024⟩,
  ⟨3814695, 0x23194040860cb143819c0d6185046891c2cb000⟩,
  ⟨3814699, 0x231940408a08706584240ce06b104889450b000⟩,
  ⟨3814701, 0x231808c08a0071538c9450e0c51128424487024⟩,
  ⟨3814702, 0x23194040860670468a1c19606b0c2891c2cb000⟩,
  ⟨3814710, 0x231940408608d14383140d60670c28c8448f000⟩,
  ⟨3814714, 0x231940408a08d143832c252067112840c2cb000⟩,
  ⟨3814825, 0x2319404046045003832c212209112890c50b024⟩,
  ⟨3815479, 0x93840c210101582ac0d63211608a142cf02c⟩,
  ⟨3815483, 0x290830408e087192900c0d61211438b04643000⟩,
  ⟨3815515, 0x290820c80604719281ac0560c71608414643000⟩,
  ⟨3815527, 0x290810c282325012821c80606b1608a1c643000⟩,
  ⟨3815531, 0x290808464a02520181ac2821051608c8450f000⟩,
  ⟨3815533, 0x290810c01a083192831c0560ab1608694393024⟩,
  ⟨3815534, 0x290810c64a141035900c18e0871048b04643000⟩,
  ⟨3815539, 0x290840408e32520181ac10e0c70158b04643000⟩,
  ⟨3815542, 0x290811c64a101031900c0d60871438b04643000⟩,
  ⟨3815609, 0x231940409a023061809c2521c91438c0424f000⟩,
  ⟨3815641, 0x290820c1824030238c942522c10c08c8450f000⟩,
  ⟨3815657, 0x290803410604b0138c948060c7104860434b024⟩,
  ⟨3815723, 0x231940408a0cb043819c0d6209084889450b000⟩,
  ⟨3815738, 0x231940408e08d06584a42422870818894603000⟩,
  ⟨3815751, 0x29081049820cb03588240ce185084891c50b000⟩,
  ⟨3815755, 0x231940408a0cb04681ac1c61051128a1c603000⟩,
  ⟨3815757, 0x290820c08a00d192832c20a4031048b04387024⟩,
  ⟨3815758, 0x280811445208d035832c156105033889450f000⟩,
  ⟨3815770, 0x231940408a08d035832c1c62250828a1c603000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part116Safe : Family 1 12 odd12Part116 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part117 : List Profile := [
  ⟨3815779, 0x231940411a02502585040d62250848a1c34b000⟩,
  ⟨3815785, 0x290811401a0cb192821c8060e30818b0450f024⟩,
  ⟨3815786, 0x231940411a04b065838c0d61850848a1c48f000⟩,
  ⟨3815794, 0x231940408e08d06585040d62251438414603000⟩,
  ⟨3815849, 0x463280811419608d081889450e1e1180c00204900a⟩,
  ⟨3815864, 0x231940409a08d06184a44121031128514603000⟩,
  ⟨3815881, 0x290820c01a04b065900c64a0270158784387024⟩,
  ⟨3815896, 0x231940409a08d070830c2522251438c04383000⟩,
  ⟨3818811, 0x29083ac58e08d0248c148060c5084848438f000⟩,
  ⟨3818859, 0x1d2940458e08d025832c0ca1690718d0c2c3000⟩,
  ⟨3819307, 0x290811458e08d075831480610918280a42c7000⟩,
  ⟨3819363, 0x1d2930411a2c7025832c0da14b0848584483000⟩,
  ⟨3819370, 0x231823408a0cb16383ac0da14b0848c142c7000⟩,
  ⟨3821931, 0x2808e9419604b04681ac0ca0e50b4838c687000⟩,
  ⟨3822042, 0x290930409a08d035830c20e3050a28d0c3c3000⟩,
  ⟨3822183, 0x280918c10e0490148b1c04a10b1828584687000⟩,
  ⟨3822379, 0x2808e9408a0cb04681ac212403033880c443000⟩,
  ⟨3822435, 0x2808e9419608d02585040d6403084880c443000⟩,
  ⟨3822647, 0x18a9c58e087192812460a0a30908e8c2cb02c⟩,
  ⟨3822651, 0x23194040922c7043840460a0c50e38d0c313000⟩,
  ⟨3822683, 0x1d2930410604b163818c0da0651a18a1438f000⟩,
  ⟨3822699, 0x1d2940410604b163819418a1690c4871c687000⟩,
  ⟨3822707, 0x2319404202087163812460a0c50e38d0c313000⟩,
  ⟨3823143, 0x2808e9408608716380a418a1690c48714687000⟩,
  ⟨3823147, 0x10948400e2c707583140523050b48624687008⟩,
  ⟨3823149, 0x23194041420490438b1c296189182859438f000⟩,
  ⟨3823150, 0x2319404142049043852c0d630513186242cb000⟩,
  ⟨3823203, 0x231940410e049163842c18a0291828584687000⟩,
  ⟨3823330, 0x231940409a08706281ac20e3050a28d0c313000⟩,
  ⟨3825979, 0x2808e9411a04501284a40ce1030b48894683000⟩,
  ⟨3826011, 0x29080b411a04b163900c0c60e30328a1c683000⟩,
  ⟨3826027, 0x2808e9411a0450128b1c0ca4030338d042c7000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part117Safe : Family 1 12 odd12Part117 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part118 : List Profile := [
  ⟨3826035, 0x2808e9411a2c701281248060650338584683000⟩,
  ⟨3826743, 0x30810c0122c701681b42423050b48d0c6c302c⟩,
  ⟨3826747, 0x290808c0920c116383ac8063050b2862438f000⟩,
  ⟨3826779, 0x1d293041062c7036812c18e0651a1862438f000⟩,
  ⟨3826795, 0x290820c58e065024831405a4031828624683000⟩,
  ⟨3826803, 0x10948458e02d03283142963050b48d04313000⟩,
  ⟨3826971, 0x23183040da04504680b458e2870a5890c683000⟩,
  ⟨3826987, 0x29081141d62c7046832c29610318285a42cb000⟩,
  ⟨3826995, 0x231812411a02d03684a419614b0848c1430b000⟩,
  ⟨3827001, 0x290811411a0c50758b1c2023050b48d0c38f000⟩,
  ⟨3827002, 0x290823408a0eb1638c142d20cb0a5840c2cb000⟩,
  ⟨3827019, 0x231811418e2c7016819411a2a70718c14687000⟩,
  ⟨3827043, 0x280918c58e08d032812419614b18285842cb000⟩,
  ⟨3827049, 0x29081141d608d163832c1c610318285a4687000⟩,
  ⟨3827050, 0x29083ac11a045163832c29610318285a42cb000⟩,
  ⟨3829815, 0x1810c0da2c709080b410e3050b48d8468702c⟩,
  ⟨3829819, 0x29081240c610116380b410e4031048d84603000⟩,
  ⟨3829851, 0x231820c09606316381b405a0651b08a1c687000⟩,
  ⟨3829863, 0x1d2850458e06d0438c940960a3063900c683000⟩,
  ⟨3829867, 0x1d2820c58e04b0368c940ca0c72018584683000⟩,
  ⟨3829869, 0x290828458e04b0438c942c24030718d0450f000⟩,
  ⟨3829870, 0x2908b1c096141192821c1464030638824683000⟩,
  ⟨3829875, 0x29084040962c70438c9404a4030b08d0450f000⟩,
  ⟨3829878, 0x290812c58e3250438504146209201831c683000⟩,
  ⟨3830059, 0x290811404a08d163819c2060eb2018a1c683000⟩,
  ⟨3830074, 0x290823409206316383ac0ce103104900c683000⟩,
  ⟨3830091, 0x23181140da0cb01682340ca2c70338a1c687000⟩,
  ⟨3830106, 0x231940409608d035832c1c60650c28a1c687000⟩,
  ⟨3830115, 0x2808e9411a04b012850458e0652018d042c7000⟩,
  ⟨3830121, 0x280918c0962c7046840c2820c7104891c683000⟩,
  ⟨3830122, 0x280918c09608d035831c2820651048894683000⟩,
  ⟨3830130, 0x280918c11a04906581ac4121410328894603000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part118Safe : Family 1 12 odd12Part118 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part119 : List Profile := [
  ⟨3830200, 0x280918c11a049061840460a1c10948894683000⟩,
  ⟨3830232, 0x280918c09608d06584a420e1450c08824687000⟩,
  ⟨3830807, 0x20948401206316380b42960ab1828d0450b008⟩,
  ⟨3830811, 0x1094841c2063163900c1d62091808a1438f000⟩,
  ⟨3830813, 0x5210608b1c15614b0758a1c3123010e3c00a001004⟩,
  ⟨3830823, 0x290810c58e087016852c18a3050b48624683000⟩,
  ⟨3830827, 0x1d2801c9822c7024821c18a2a70a58624603008⟩,
  ⟨3830829, 0x231940458e049043852c18a0a30c48c14683000⟩,
  ⟨3830830, 0x231940458e049043852c18a0a31828624683000⟩,
  ⟨3830835, 0x29084040922c7016821c18a4031828624683000⟩,
  ⟨3830837, 0x290812458e0870908314146325182900c683000⟩,
  ⟨3830838, 0x2808e940922c704384841460c52018c046c3000⟩,
  ⟨3830841, 0x2319404182049163821c2422090e38d0c547000⟩,
  ⟨3830842, 0x2319404092101163821c0c62090e38d0c547000⟩,
  ⟨3830859, 0x418e949822c7025831c0da0650c48d0c38f000⟩,
  ⟨3830867, 0x10918c0da06316380b42960651828d0450b000⟩,
  ⟨3830873, 0x231812c58e00d070831c54e02d0c4882448f004⟩,
  ⟨3830874, 0x418e9498204b163818c0da0651a1871c50b000⟩,
  ⟨3830883, 0x10948458e14101683140ca4031438d04547000⟩,
  ⟨3830889, 0x2908b1c01a04904383142823252018c1438f008⟩,
  ⟨3830890, 0x290820c58e049062819464a4030b08c14683000⟩,
  ⟨3830897, 0x290840458e04b04380b418e4031048624683000⟩,
  ⟨3830898, 0x290840458e049043831464a4031828584683000⟩,
  ⟨3831016, 0x290820c01a2c70268c948060c7182860c343008⟩,
  ⟨3867063, 0x1093040164010f48f0c21212106587842c702c⟩,
  ⟨3867099, 0x290930401a08302690047860270648704247014⟩,
  ⟨3867319, 0x5810c80226704287a470a3c3012829424702c⟩,
  ⟨3867367, 0x3093042d640102687a4786065052868430f000⟩,
  ⟨3867447, 0x10908c0164011c2899c0c6067100842c2c702c⟩,
  ⟨3867451, 0x28085ac842045046900c04a029110842424b000⟩,
  ⟨3867495, 0x260908c2d604b04690041961410b18804213000⟩,
  ⟨3867502, 0x260908c2d604b200832c11a1431108584213000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part119Safe : Family 1 12 odd12Part119 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part120 : List Profile := [
  ⟨3867507, 0x260908c2d604b046900419614108488042c7000⟩,
  ⟨3867543, 0x231908c09a02720082344ce0a50648704247000⟩,
  ⟨3867547, 0x231908c09a08d200899c04e0c30338704443000⟩,
  ⟨3867549, 0x231908c09a08d200899c04e0c90528704247000⟩,
  ⟨3867559, 0x260908c2d608d200813404a067081861c443000⟩,
  ⟨3867571, 0x28085ac84204d046900c04a067084858c247000⟩,
  ⟨3867573, 0x28085ac09a08d210900c04a0a5091842424b000⟩,
  ⟨3867574, 0x28085ac09a421046900c1920a50848704247000⟩,
  ⟨3867879, 0x3093042d640102682947861e90328594303000⟩,
  ⟨3867885, 0x26082042d604d2008f0c3d20a50c1828c2cb000⟩,
  ⟨3867959, 0xb021908454e403046819c0c61650b1c0b2051012⟩,
  ⟨3867963, 0x4c10b581148022a70628f0c0ce1090b1c002009012⟩,
  ⟨3868007, 0x28085ac84204b046900c196141032858c2cb000⟩,
  ⟨3868011, 0x260908c09622903282348020cb07183942c7000⟩,
  ⟨3868013, 0x521260812c8023c3065838c2120e50b1c002009012⟩,
  ⟨3868014, 0x260908c09622920082340ca0cb07183942c7000⟩,
  ⟨3868061, 0x26088a484608d026900404e0a50648704307000⟩,
  ⟨3868071, 0x26088a484208d026852c3d2027062860c2c7000⟩,
  ⟨3868077, 0x290930484208d026852c19210907287842c7000⟩,
  ⟨3868085, 0x290930411a42102683242960270b1860c2cb000⟩,
  ⟨3868089, 0x290930411a421026852c1921090b187841cb000⟩,
  ⟨3868103, 0x26088a4846027046900409a0a50648704307000⟩,
  ⟨3868107, 0x290808498200d210809c19614b0c487043c7014⟩,
  ⟨3868109, 0x26088a484608d026809c8020c9052860c383000⟩,
  ⟨3868110, 0x26088a484640102682340ca0a50648394383000⟩,
  ⟨3868215, 0x10802c8422a7201899c04a10b120848424b02c⟩,
  ⟨3868219, 0x1093042d6423200831448210b014849430f000⟩,
  ⟨3868263, 0x2908184982421025852c2162410e3868c30f000⟩,
  ⟨3868270, 0x280812c2d608321082848062410e386242cb000⟩,
  ⟨3868275, 0x231812c8420851338a9c0ca0c50a58984313000⟩,
  ⟨3868278, 0x231812c8422a7042899c18a14b0328984313000⟩,
  ⟨3868317, 0x290808c00e421026899c8060270648904313010⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part120Safe : Family 1 12 odd12Part120 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part121 : List Profile := [
  ⟨3868327, 0x3093042d642102687a42960a31208594313000⟩,
  ⟨3868341, 0xb5821484204d133900c18a1e90808904313000⟩,
  ⟨3868359, 0x2318184842267026809c3d214b0d08904313000⟩,
  ⟨3868366, 0x290908410604d133900c1920651308684313000⟩,
  ⟨3868380, 0x231908409a0c113382143d214b0d18904313000⟩,
  ⟨3868387, 0x109484982421064852c2162410e3868c30f000⟩,
  ⟨3868389, 0x290930484200d02683242960271208624343004⟩,
  ⟨3868390, 0x30918c84204d13387a42960651308684313000⟩,
  ⟨3868439, 0x29081049824210a5832c216201130849430f000⟩,
  ⟨3868443, 0x2909304842045046852c196201084898424b000⟩,
  ⟨3868445, 0x290930408a421046852c196201130842424b000⟩,
  ⟨3868455, 0x280810c2d6421201819c11a0c5120871c30f000⟩,
  ⟨3868459, 0x28085ac842045046900c18a067084890438f000⟩,
  ⟨3868461, 0x280808c08600b21088a48060c5120862438f018⟩,
  ⟨3868462, 0x28085ac842045033900c11a0c5120842438f000⟩,
  ⟨3868467, 0x1094042d642120183140ce10b120861c38f000⟩,
  ⟨3868469, 0x280810c2d6421046900c18a029092890430f000⟩,
  ⟨3868470, 0x280810c2d6421201823418a067120871c30f000⟩,
  ⟨3868473, 0x28081142d6421046900c18a109014890424b000⟩,
  ⟨3868474, 0x28085ac842045046900c18a067084890438f000⟩,
  ⟨3868487, 0x2908184982421025852c34610b0e3890430f000⟩,
  ⟨3868494, 0x290930409642105082342961a30e3890430f000⟩,
  ⟨3868515, 0x2909304096421046832c2961090b08984403000⟩,
  ⟨3868517, 0x290930409608d210832c2962610848584403000⟩,
  ⟨3868518, 0x2909304096421046832c29626110084242c3000⟩,
  ⟨3868522, 0x2909304096421046832c29610910083942c7000⟩,
  ⟨3868524, 0x2909304096421046832c29620108483942c7000⟩,
  ⟨3868855, 0x6100587a408e3c320082945ca0a3091c0b205101a⟩,
  ⟨3868987, 0x260908c45204704683048020671228394387000⟩,
  ⟨3869079, 0x260908c45202704681348020a5064848c383000⟩,
  ⟨3869083, 0x260908c45208d023809c802067065870c247000⟩,
  ⟨3869085, 0x260908c45208d026809c19202b05287243c3000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part121Safe : Family 1 12 odd12Part121 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part122 : List Profile := [
  ⟨3869107, 0x260908c45208d026900404e067012848c387000⟩,
  ⟨3869113, 0x260908c45208d02690041921210138784387000⟩,
  ⟨3869239, 0x908c2d60612608404802245093829c24b014⟩,
  ⟨3869243, 0x2908084016267210809480610b090849448b014⟩,
  ⟨3869335, 0x231811c04e26704287a414a3c3200830c48b000⟩,
  ⟨3869339, 0x1918c08e085133809c3d24011e180a4247014⟩,
  ⟨3869341, 0x231811c10a2670f4809c786401061829448b000⟩,
  ⟨3869463, 0x463211811c0c6067133842c8022450e1c002009016⟩,
  ⟨3869467, 0x280918c08e421046832c0ce0e50848724443000⟩,
  ⟨3869469, 0x231908c08e0e1046899c8020cb0728494443000⟩,
  ⟨3869483, 0x28085ac08a02504690840ce4030848914387000⟩,
  ⟨3869491, 0x28085ac08e421046818c0ce3850848724443000⟩,
  ⟨3869497, 0x28085ac08a42104680948060290848494443000⟩,
  ⟨3869498, 0x280811c2d6421046818c0ce3850848724443000⟩,
  ⟨3869575, 0x260908c04e229046813419202b0528724403000⟩,
  ⟨3869579, 0x260908c08a229046832404e401014870c403000⟩,
  ⟨3869581, 0x290930411a421026832414a0e50848724403000⟩,
  ⟨3869582, 0x231940484204d04683241ca0a50848724403000⟩,
  ⟨3869587, 0x231908c04e08d023899c802067065870c247000⟩,
  ⟨3869589, 0x231908c11a04d01383244ce401052848c383000⟩,
  ⟨3869590, 0x463280908409a10b061819c392201111c002009016⟩,
  ⟨3869593, 0x231940484204704683240520e50848724443000⟩,
  ⟨3869594, 0x231940484208d023819c1960e50848724443000⟩,
  ⟨3869596, 0x2319404842047046832414a0e5084872448b000⟩,
  ⟨3869751, 0x93848c60612008f0c146121140859448b018⟩,
  ⟨3869755, 0x1094849820c10039004786121150859448b014⟩,
  ⟨3869853, 0x463280811c04e3c3061900414a1e30e3c00200901a⟩,
  ⟨3869863, 0x3093042d604d0528f0c3d20a32008594307000⟩,
  ⟨3869869, 0x290808c98204d1e190041921650c1828c503000⟩,
  ⟨3869877, 0x290930401604d1e183248020a50518594307004⟩,
  ⟨3869881, 0x290808c9820c10268f0c0562810b287243c7000⟩,
  ⟨3869975, 0x290930408e421084818c0ce08d1408914393000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part122Safe : Family 1 12 odd12Part122 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part123 : List Profile := [
  ⟨3869979, 0x260908c45204707082348020631508914387000⟩,
  ⟨3869981, 0x260811c846229060823405614b1508914387000⟩,
  ⟨3869995, 0x260908c08a22904683140ce4010818914503000⟩,
  ⟨3870003, 0x260908c2d604704690040c60670848914387000⟩,
  ⟨3870009, 0x260908c08a22904684048020c51508914387000⟩,
  ⟨3870010, 0x290930484204504683040ce2450b28a04393000⟩,
  ⟨3870087, 0x26088a484602704681340560c90a58784387000⟩,
  ⟨3870091, 0x26088a484608d013832429604d0158784387000⟩,
  ⟨3870093, 0x26088a484608d026809c19202b0528784393000⟩,
  ⟨3870094, 0x290930414242104681340ce1e1072888c393000⟩,
  ⟨3870101, 0x26088a484608d026809c19214b0158784387000⟩,
  ⟨3870105, 0x26088a4846047046852c04e02b065870c3c7000⟩,
  ⟨3870108, 0x26088a484604704683848022a1065860c387000⟩,
  ⟨3870115, 0x260908c45208d026852c0560270648784387000⟩,
  ⟨3870121, 0x260908c11a229026852c18a02b013878c387000⟩,
  ⟨3870129, 0x290930411a421026852c1920270c1870c2cb000⟩,
  ⟨3870136, 0x290930411a421026852c1921031408594307000⟩,
  ⟨3870231, 0x231811c842267042818c29610b1538a84483000⟩,
  ⟨3870235, 0x231811c4ce42103182142962a70858a84483000⟩,
  ⟨3870237, 0x290811c18242113382148062a112080a4313000⟩,
  ⟨3870247, 0x30918ca0204321080a44822a10b28724313000⟩,
  ⟨3870251, 0x10918c8460c5133842c0560291208a84393000⟩,
  ⟨3870253, 0x21918c046421133831454e2411508624393000⟩,
  ⟨3870254, 0x2319404086081210852c4822a10b2862438f000⟩,
  ⟨3870259, 0x23182148420471338a9c0c614b0858904543000⟩,
  ⟨3870261, 0x231810c842085133831454e14b1208a84313000⟩,
  ⟨3870262, 0x231810c8422670428a9c18a14b1208a84313000⟩,
  ⟨3870265, 0x231811c182421133821454e14b1208a84313000⟩,
  ⟨3870266, 0x231811c8420c1042899c54e14b1208a84313000⟩,
  ⟨3870343, 0x30918c00a423133813421602b0e48a043c7010⟩,
  ⟨3870347, 0x10918c00e267210832429610b1538a04307010⟩,
  ⟨3870349, 0x231808c846007133813419210b200860c503010⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part123Safe : Family 1 12 odd12Part123 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part124 : List Profile := [
  ⟨3870350, 0x20918c142007210899c2962a71508624483010⟩,
  ⟨3870357, 0x231811c10a421133830c2161e90a58a0448b000⟩,
  ⟨3870361, 0x231811c18226721082142961e9140862448b000⟩,
  ⟨3870364, 0x290811c84226707082148060c9140862448b000⟩,
  ⟨3870939, 0x290803409a027192900c19206b1048514247004⟩,
  ⟨3871287, 0x908c2022670438e140c6401142880c24b02c⟩,
  ⟨3871291, 0x1094042d64210808e1404a187092891c50b000⟩,
  ⟨3871335, 0x28085ac09642104380948060290518a1430f000⟩,
  ⟨3871347, 0x211812c2d6087080899c70a0252008a142c3000⟩,
  ⟨3871350, 0x290812c842087133900c0c6143051898c50b000⟩,
  ⟨3871387, 0x231908c09a0851339004192145091880c217000⟩,
  ⟨3871411, 0x28085ac09a087210900c04a145085861c24b000⟩,
  ⟨3871443, 0x231908c10a04b133830c28a10b104891c4c7000⟩,
  ⟨3871459, 0x290821c096421133900c04a14508586044c7000⟩,
  ⟨3871799, 0x290810c0164c103090842421650e3891c50b018⟩,
  ⟨3871803, 0x10948498200b08090840c61651238a1438f018⟩,
  ⟨3871835, 0x4632808034096063210838c48e2850e3c012011016⟩,
  ⟨3871847, 0x28081842d604b21085048060650b2871c50b000⟩,
  ⟨3871851, 0x28085ac09600d210819418a4030a08a1438f004⟩,
  ⟨3871853, 0x28085ac0960a10439084806141142859438f000⟩,
  ⟨3871854, 0x28085ac0960a1210821c8061410b28a1438f000⟩,
  ⟨3871859, 0x28085ac09610104390848060630e3859450b000⟩,
  ⟨3871862, 0xb593040960872108a9c0c614b051859450b000⟩,
  ⟨3871929, 0x290930400e04d210809c1921450b2862448f004⟩,
  ⟨3871947, 0x231940401a0270268324412145035891c313004⟩,
  ⟨3871961, 0x2318034a0204d01390841921451238684313004⟩,
  ⟨3871971, 0x2908134842087013832464a4030a28594303000⟩,
  ⟨3871977, 0x290813404e4210438c941924030a28594303000⟩,
  ⟨3872279, 0x20918c846267031900405210b1018494483000⟩,
  ⟨3872283, 0x10918c846267031900440610b014890424b000⟩,
  ⟨3872285, 0x46321183044ce40110180a44821250c4c002005004⟩,
  ⟨3872295, 0x290818408600b0a581ac64a385104861c483018⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part124Safe : Family 1 12 odd12Part124 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part125 : List Profile := [
  ⟨3872299, 0x10948498200b062842c0d6401014861c483018⟩,
  ⟨3872301, 0x290810c98200b04390842960c50c38a1438f018⟩,
  ⟨3872302, 0x290810c10200b0a58c9470a06b104861c483018⟩,
  ⟨3872307, 0x1094042d64212018314216029092861c483000⟩,
  ⟨3872309, 0x2194042d60872108314806029092861c50b000⟩,
  ⟨3872310, 0x2194042d6421043831470a14b092861c50b000⟩,
  ⟨3872313, 0x5010b590848060c50c3842c24a029120c00a001004⟩,
  ⟨3872314, 0x5010b5908418a3850a5842c30e125120c00a001004⟩,
  ⟨3872327, 0x30918ca0204b210850c2162470e3898430f000⟩,
  ⟨3872339, 0x231812c10a063210899c54e143085891c4c3000⟩,
  ⟨3872342, 0x231812c10a421153818c4ce143085891c4c3000⟩,
  ⟨3872355, 0x290930409608706281ac80210b014861c4c3000⟩,
  ⟨3872357, 0x25930410e16b2108a9c1460c50a5861c50b000⟩,
  ⟨3872358, 0x260812c2d64210438a9c18a14b051861c50b000⟩,
  ⟨3872369, 0x280812c10e16b21084048060c50c3871c50b000⟩,
  ⟨3872370, 0x25908c2d6087080899c806063104871c50b000⟩,
  ⟨3872372, 0x260812c10e16b2108a9c18a14b0518a1430f000⟩,
  ⟨3872395, 0x231808ca020c9026809c41206b0c3891c50b000⟩,
  ⟨3872409, 0x231940409a0852108324406187085851448f000⟩,
  ⟨3872419, 0x290930409a08706481ac296027104861c50b000⟩,
  ⟨3872433, 0x290930409a421043830c04e14b092859450b000⟩,
  ⟨3872451, 0x10918ca0242106480a421618712386844c3000⟩,
  ⟨3872465, 0x231908c10a04d064809c296325104861c483000⟩,
  ⟨3872481, 0x290930484204d043832404e14b0c0859450b000⟩,
  ⟨3872482, 0x290930409a421043832429610b0c089842cb000⟩,
  ⟨3872823, 0x28085ac202047031821c70a06b170900450b000⟩,
  ⟨3872827, 0x28085ac1820470439084242385170872450b000⟩,
  ⟨3872923, 0x231940404604d013830c0d62091238b8450b000⟩,
  ⟨3872947, 0x231908c09a0870138c9404a14501587245c3000⟩,
  ⟨3872953, 0x231908c09a087192809404e02b0a287245c3000⟩,
  ⟨3873303, 0x181048c650101480ac0d62471018a145c3008⟩,
  ⟨3873307, 0x231908c1c204703182144ce401160891450b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part125Safe : Family 1 12 odd12Part125 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part126 : List Profile := [
  ⟨3873309, 0x231908c08e0c1042899c0560291238b0450b000⟩,
  ⟨3873319, 0x290810c04a08713380a405606b2018a14583000⟩,
  ⟨3873323, 0x1094840164c101281ac0560291708a1448f008⟩,
  ⟨3873325, 0x21908c98216b043809405202b1428b84393000⟩,
  ⟨3873326, 0x43040908c98216b1048a145c22450e4c00201500c⟩,
  ⟨3873331, 0x290840408e087031899c84240314284944c7000⟩,
  ⟨3873333, 0x290810c10e421012899c24240314284944c7000⟩,
  ⟨3873334, 0x21185ac08e101031821c4ce3852008a1424b000⟩,
  ⟨3873337, 0x290830408e08713390842424030928a144c7000⟩,
  ⟨3873338, 0x280811c18216b04390842423851708a14393000⟩,
  ⟨3873419, 0x231808ca0204d064809c0d6187104891c50b000⟩,
  ⟨3873427, 0x231908c10a04d013830c28a325104891c5c3000⟩,
  ⟨3873433, 0x290821409a267210900c1920270a2848c24f000⟩,
  ⟨3873434, 0x231908c10a04d060899c28a4010918b0424f000⟩,
  ⟨3873815, 0x181048c65010a580ac0d6281170891424f008⟩,
  ⟨3873819, 0x290808c182047192900c05606b1408b8448b000⟩,
  ⟨3873821, 0x231808c8460470608c940562811708914393000⟩,
  ⟨3873831, 0x231810c10e0c51928a9c05614b0358b84503000⟩,
  ⟨3873835, 0x10918ca0200b062852c05606b1708a1448b008⟩,
  ⟨3873837, 0x21930484616b04380ac18a14b1708a1438f000⟩,
  ⟨3873838, 0x290810c98208721083142962e10c48a0438f000⟩,
  ⟨3873843, 0x26084042d60870238a9c0c606b2008b8450b000⟩,
  ⟨3873845, 0x21940410e16b210848418a4031708a1438f000⟩,
  ⟨3873846, 0x231840408e087210818c54e3251708a04393000⟩,
  ⟨3873849, 0x28083042d608702390842424031708a1438f000⟩,
  ⟨3873850, 0x231830410e0471928a9c24206b2008b84503000⟩,
  ⟨3873931, 0x463280809c09a14b10481ac3062e1142c002009006⟩,
  ⟨3873945, 0x290808c1820472108c94806281170860c38f000⟩,
  ⟨3873955, 0x290813410e02719285140d602b064900c2cb000⟩,
  ⟨3873961, 0x290930409a08701380ac1921451e18594393000⟩,
  ⟨3873969, 0x2318134842087192830c04e1e90a287242cb000⟩,
  ⟨3873976, 0x290930484204d080821c18a1c91408b84313000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part126Safe : Family 1 12 odd12Part126 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part127 : List Profile := [
  ⟨3875053, 0x50100685ac09a421201831c1c6181181c012011012⟩,
  ⟨3875127, 0x10908c01202d0558484196287084889460702c⟩,
  ⟨3875131, 0x290811405a08d0128e1450e129084819c44b000⟩,
  ⟨3875163, 0x114908c05a04b046900c1960e30328a1c30b000⟩,
  ⟨3875175, 0x21188a40960cb0a0823405a0ab032889450f000⟩,
  ⟨3875179, 0x28088a408a025032823484238503388942c7000⟩,
  ⟨3875181, 0x521260812c19640107184247861850b1c002009012⟩,
  ⟨3875182, 0x28088a408a421065823415606503388942c7000⟩,
  ⟨3875187, 0x290812c11a0250168e14212141094889450f000⟩,
  ⟨3875229, 0x231813405a08d21087a414a10906188943c3000⟩,
  ⟨3875245, 0x231908c09a08d01690041920a5084878430b000⟩,
  ⟨3875253, 0x231813411a423016832424228708488943c3000⟩,
  ⟨3875257, 0x231813411a02d0f4809450e10909084a444b000⟩,
  ⟨3875277, 0x231811405a08d21087a419610911282943c3000⟩,
  ⟨3875289, 0x231811411a02d0f4832c2120e314384a444b000⟩,
  ⟨3876919, 0x16b211840408e0630168a1c806245181c00200901a⟩,
  ⟨3876923, 0x16b211811c05a101031900c50e245181c00200901a⟩,
  ⟨3877021, 0x52102680b404e02b0648294806129093c00200901a⟩,
  ⟨3877037, 0x430b5908c04a02d0158294806245181c00200901a⟩,
  ⟨3877045, 0x521026830c05a0270529004156129181c01200101a⟩,
  ⟨3877049, 0x52102380b48060c90138a1c2423c3122c00200901a⟩,
  ⟨3877143, 0x290811c0ce02d08482341961850948a1c807000⟩,
  ⟨3877147, 0x231908c08e0c101682340ce4010c28914447000⟩,
  ⟨3877149, 0x290808c08e02d06584242522872018614607000⟩,
  ⟨3877163, 0x231908c08a025046819c05a1091228a1c44b000⟩,
  ⟨3877171, 0x231908c08e08d03180b40ce109143889448b000⟩,
  ⟨3877177, 0x290808c08e0cb016900c2521091438c0c30b000⟩,
  ⟨3877178, 0x290930408e08d06090840ce1c91228614447000⟩,
  ⟨3877261, 0x231811411a4210f480b42120cb052878444b000⟩,
  ⟨3877269, 0x114908c09a08d013832405a0a520082ac247000⟩,
  ⟨3877273, 0x231908c08e0e104680b4192401111861448b000⟩,
  ⟨3877276, 0x28088a408a0e104690841920ab112870c48b000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part127Safe : Family 1 12 odd12Part127 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part128 : List Profile := [
  ⟨3877289, 0x290808c98204d06484247861e11438614393000⟩,
  ⟨3877297, 0x231908c08e08d064848405a401013888c48b000⟩,
  ⟨3877304, 0x290930411a04d08090841921c9111878430b000⟩,
  ⟨3878967, 0x280810c2d6121012821c80628719081ac607000⟩,
  ⟨3878971, 0x1094042d60630808e140d6209180891c50b000⟩,
  ⟨3879003, 0x521025818c05a4030718194842321142c002009016⟩,
  ⟨3879015, 0xb5908c28204b043831c64a4030518824643000⟩,
  ⟨3879019, 0xb5820c84604b06381948063250b08c84413000⟩,
  ⟨3879021, 0xb5908c0960870a0828c64a4030638c84413000⟩,
  ⟨3879022, 0xb5908c0961410438c948060c70518c84413000⟩,
  ⟨3879027, 0x28085ac20204b012821c806421190858450b000⟩,
  ⟨3879030, 0xb5908c09608719285048060c70518824643000⟩,
  ⟨3879097, 0x290813405a087012900c04e4210908c0450b000⟩,
  ⟨3879129, 0x290820c09a027061900c64a1290d08c0450f000⟩,
  ⟨3879145, 0x290813410e02720180948423250c08514603000⟩,
  ⟨3880983, 0x521030811c05a02b2018b04252321142c00201100a⟩,
  ⟨3880987, 0x231808c18242302380b40562c11238c8450b000⟩,
  ⟨3880989, 0x290808c18204701680ac8061291608c8450b000⟩,
  ⟨3880999, 0x430b5908c98202501589146022850e4c00200900a⟩,
  ⟨3881003, 0x808ca0216b01280ac70a06b1238c0450b008⟩,
  ⟨3881005, 0x21808c2d642326080940562451808a14393000⟩,
  ⟨3881006, 0x50102182042d642105589146022850e4c00201500c⟩,
  ⟨3881011, 0x8085ac982423023818c10e2870e48c84607000⟩,
  ⟨3881013, 0x2185ac846121043809405a3852008c0450b000⟩,
  ⟨3881014, 0x28085ac202047031821c70a4010358c0450b000⟩,
  ⟨3881017, 0x6085ac982423023821c2422870e48c84607000⟩,
  ⟨3881018, 0xb5930408e423031840410e2870e48c84607000⟩,
  ⟨3881113, 0x231808c1820472118c943921231438b04643000⟩,
  ⟨3881129, 0x290813410e025016809c0561452018f0c603000⟩,
  ⟨3881137, 0x231908c09a02d061821c04e1452008c0424f000⟩,
  ⟨3881144, 0xb59304182047211821c2421c91438c84607000⟩,
  ⟨3883323, 0x1d2908c1d608d024809470a1030338394687000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part128Safe : Family 1 12 odd12Part128 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part129 : List Profile := [
  ⟨3883355, 0x46321183ac11a04b065838c1ca401084c00201d014⟩,
  ⟨3883371, 0x231908c1960eb046812c21240107183942c7000⟩,
  ⟨3883379, 0x26082342d606d024832c8420650338584687000⟩,
  ⟨3883482, 0x231940410600d0268f0c8021070648704247014⟩,
  ⟨3883623, 0x3093042d604903680a40ca3c3200871430f000⟩,
  ⟨3883630, 0x4185ac0920a107581b470a3c3200871430f000⟩,
  ⟨3883726, 0x231820409a423075842c14a4010c3868c38b000⟩,
  ⟨3883750, 0x308e9498204d0328f0c14a1e91a18604347000⟩,
  ⟨3883819, 0x290823404a0490759084052403084839438b000⟩,
  ⟨3883875, 0x28082342d60cb025908428240308488042c7000⟩,
  ⟨3883882, 0x280832c11a16b02590848061430848584443000⟩,
  ⟨3884087, 0x4c10b5812454e0a30908c1418a3c31a1c002009012⟩,
  ⟨3884091, 0x1185ac0920eb211830460a4030b2862438f000⟩,
  ⟨3884123, 0x1d2830410600d02583ac0da2c7201862438f014⟩,
  ⟨3884139, 0x280820c2d604b032908418a1690c48d0c38f000⟩,
  ⟨3884147, 0x1094042d60650628f0c60a1690a0871c687000⟩,
  ⟨3884315, 0x10801c1820eb11481b40ce3c32008e141cb014⟩,
  ⟨3884331, 0x29083ac09208d210832c0ce10320183942cb000⟩,
  ⟨3884339, 0x4c10b581240da06303384247864010e3c002009012⟩,
  ⟨3884345, 0x21181241d608d0b5831460a1211c2840c687000⟩,
  ⟨3884346, 0x29081241d608d210832c0ce40308185941cb000⟩,
  ⟨3884363, 0x290801c1d604b0658234842109071900c1cb014⟩,
  ⟨3884387, 0x28085ac11a04b032908419614b0b485842cb000⟩,
  ⟨3884393, 0x231908c0960eb046832c21240107183942c7000⟩,
  ⟨3884394, 0x290930409608d210832c0ca14b07285942c7000⟩,
  ⟨3884472, 0x290823498204921084041923430f0839438f000⟩,
  ⟨3884490, 0x290820c01a04d075908420e0c92018624383014⟩,
  ⟨3884583, 0x30810c2d626721081b42963851208714313000⟩,
  ⟨3884587, 0x1185ac0920eb062842c8422a7201861c38b000⟩,
  ⟨3884589, 0x21808ca0216b0628f0c806305120861c38f000⟩,
  ⟨3884590, 0x4085ac0920eb036852c84210b1c2861c38b000⟩,
  ⟨3884643, 0x10930484616b062842c2963050e3890430f000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part129Safe : Family 1 12 odd12Part129 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part130 : List Profile := [
  ⟨3884650, 0x4181242d60eb062908454e10b201861c38b000⟩,
  ⟨3884686, 0x408e9498204d036852c2162c7120861c38b000⟩,
  ⟨3884710, 0x30930409a16b036908429610b120861c38b000⟩,
  ⟨3884746, 0x290820c09a267210832420e4031208624343000⟩,
  ⟨3884770, 0x290930401a04d210852c1921071208624343004⟩,
  ⟨3884811, 0x290930408a08d065908421214b100898438b000⟩,
  ⟨3884835, 0x260908c2d608d024832c296103182880430f000⟩,
  ⟨3884841, 0x29082340920c507590842961091c2839438b000⟩,
  ⟨3884842, 0x290930411a0490659084296109100839438b000⟩,
  ⟨3884867, 0x1094849820cb210852c2161a30e2890430f000⟩,
  ⟨3884874, 0x290811411a0cb21083ac8061090a1898438b000⟩,
  ⟨3884897, 0x260908c11a16b024832c2961091828584403000⟩,
  ⟨3884898, 0x260908c11a16b024832c2961091828584403000⟩,
  ⟨3884904, 0x29082340960eb21083142961090b4839438f000⟩,
  ⟨3887159, 0xb5908c242087192812404a0a31c28c14687000⟩,
  ⟨3887163, 0xb581240c61010438c940da3850358c14687000⟩,
  ⟨3887195, 0x5011d2812c0c638516381941c62851a1c00200900e⟩,
  ⟨3887207, 0xb5908c282025192821c0923850518c14687000⟩,
  ⟨3887211, 0x280820c2d604b0128e140ca1612108d0c50b000⟩,
  ⟨3887213, 0x28082842d604b0438e148421610718d0c50b000⟩,
  ⟨3887214, 0x28085ac14204b1c2821c1c64210b08d0c50b000⟩,
  ⟨3887219, 0xb584048460870248c9404a3851828584687000⟩,
  ⟨3887222, 0xb581b40921010438c940c63850358c14687000⟩,
  ⟨3887322, 0x231820ca0204d0838324842343091868450b000⟩,
  ⟨3887655, 0x28085ac10e04901280a42164210c3900c38b000⟩,
  ⟨3887659, 0x28081242d608701280a4216187210900c38b000⟩,
  ⟨3887661, 0x2194048c608701280a458e1870e28a14803000⟩,
  ⟨3887662, 0x52105081241d61871e1900c4c61c5104c00200900a⟩,
  ⟨3887687, 0x30940474a04b03280a40d64030c38a14407000⟩,
  ⟨3887715, 0x280821c09216b01280a4216421201861c38b000⟩,
  ⟨3887717, 0x280821c74a04b01280a41462c7201861c50b000⟩,
  ⟨3887718, 0x308e94982423024850c2162630c3871448f000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part130Safe : Family 1 12 odd12Part130 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part131 : List Profile := [
  ⟨3887842, 0x280813410e16b064842c842145201861c343000⟩,
  ⟨3891255, 0x28081842d6121024828c2524010558d04607000⟩,
  ⟨3891259, 0x1085ac05a06d03184048021690948d04607000⟩,
  ⟨3891291, 0x231820c09606301681b458e0651a18a1c6c3000⟩,
  ⟨3891303, 0x3085ac28202d03681940963c32008d042d3000⟩,
  ⟨3891307, 0x4185ac98204b03281b418e1611e19004683000⟩,
  ⟨3891309, 0x4185ac8460a102583ac2c20ab1a18d8450f000⟩,
  ⟨3891310, 0x280820c2d604b032858418e0ab1e19004683000⟩,
  ⟨3891315, 0x1085ac05a06d03285048060c71a08f0c60b000⟩,
  ⟨3891318, 0x3085ac98206d02585041461291a18d8450f000⟩,
  ⟨3891420, 0x231820c09a423075830c20e1a11a18a1c607000⟩,
  ⟨3891436, 0x4183ac14216b21181341561811a18a1c607000⟩,
  ⟨3891483, 0x2283040da02d11482340ce2871c284a444b000⟩,
  ⟨3891499, 0x21180941d622902482342060671c2900430b000⟩,
  ⟨3891507, 0x290812405a08d012819c2121291c2900430b000⟩,
  ⟨3891513, 0x231908c09202504683ac2421031828d0444b000⟩,
  ⟨3891514, 0x23181b409208d075832c2064210338d0c30b000⟩,
  ⟨3891531, 0x21180b445204b063819411a0e31c28614803000⟩,
  ⟨3891539, 0x108e9405a06d063819c30a10920184a46c3000⟩,
  ⟨3891545, 0x290812c05a08d063838c70a1090948614803000⟩,
  ⟨3891546, 0x52102583ac1c60c720190842121851b0c00200900e⟩,
  ⟨3891555, 0x211809411a02d03288a40920671c28614803000⟩,
  ⟨3891561, 0x211812c1d6229046838c2060c71c2900430b000⟩,
  ⟨3891562, 0x231908c1d608d06581241c61031828614687000⟩,
  ⟨3891569, 0x280812c04a10104688a425238520086142c7000⟩,
  ⟨3891570, 0x26081b409608d0b5840c2820c70949004683000⟩,
  ⟨3891640, 0x1d2930411a04921183242421030f08d0444b000⟩,
  ⟨3891672, 0x231823484604b075831c1c61072008604683000⟩,
  ⟨3895319, 0x41231818c05a06d1638a1c48e3011b0c00201100a⟩,
  ⟨3895323, 0x10918c1c206303680b458e2871238c046c3000⟩,
  ⟨3895325, 0x521011830405a2c70558a1c48e3011b0c00200500c⟩,
  ⟨3895335, 0x16b211821c04a0490518c9460a4031a0c00201500c⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part131Safe : Family 1 12 odd12Part131 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Part132 : List Profile := [
  ⟨3895339, 0x521005930409202504381ac682401181c02201500c⟩,
  ⟨3895341, 0x290810c04600b01680948421691a0891c60700c⟩,
  ⟨3895342, 0xa10b5812410e06d19281ac8063051a0c00201500c⟩,
  ⟨3895347, 0x28084042d6063024821c0d62092018d04607000⟩,
  ⟨3895349, 0x2185ac846025090821c05a4031438d04607000⟩,
  ⟨3895350, 0xb584040c6049036821c64a06b182900c683000⟩,
  ⟨3895353, 0x6085ac092423016848410e4031048d04607000⟩,
  ⟨3895354, 0x28085ac092063080821c0d64031048d04607000⟩,
  ⟨3895367, 0x6123180b40ca06d0258b1c50e3431b0c00201500c⟩,
  ⟨3895371, 0x290820c01a04b06380b40ca2c720188246c300c⟩,
  ⟨3895373, 0x290828410600d02580b458e0ab1238a1c6c300c⟩,
  ⟨3895374, 0x5010418e94096065163831c1563431b0c00201900e⟩,
  ⟨3895379, 0x521031812c05a065163900c412341142c01200100a⟩,
  ⟨3895382, 0x74a4c1025818c0da2c71238d0450b000802402a01100e⟩,
  ⟨3895385, 0x290830410604b00680b458e385104891c50b00c⟩,
  ⟨3895386, 0x463280812c0c60e316381946862871b0c00200900e⟩,
  ⟨3895388, 0x521041812c1820eb16382ac6862871b0c00201900e⟩,
  ⟨3895395, 0x1085ac28242301280b40ca1691828d0c6c3000⟩,
  ⟨3895397, 0x280821c2d614102580941464210b48d0c6c3000⟩,
  ⟨3895398, 0xb58504846087025828c64a0c70559004683000⟩,
  ⟨3895401, 0xb5908c01a04b043831c2c20e31928e14803008⟩,
  ⟨3895402, 0x4185ac09642306381942c23252018824683000⟩,
  ⟨3895404, 0x28082842d604b043838c2c24210b48d0c6c3000⟩,
  ⟨3895409, 0x8085ac982423025809410e1612008d0450b000⟩,
  ⟨3895410, 0xb5930420204b043908c18e1611048d0c6c3000⟩,
  ⟨3895412, 0xb5930484608702585041460c71048d0c6c3000⟩,
  ⟨3895480, 0x52126081342420c90838824686129142c00200900e⟩,
  ⟨3895512, 0x290820c09a0c308383ac8061a11e18a1c603000⟩,
  ⟨3895528, 0x280918c10e04d083850418e1a11e19004603000⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Part132Safe : Family 1 12 odd12Part132 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd12Group0 := odd12Part000 ++ odd12Part001
private theorem odd12Group0Safe : Family 1 12 odd12Group0 := appendFamilies odd12Part000Safe odd12Part001Safe

private def odd12Group1 := odd12Part002 ++ odd12Part003
private theorem odd12Group1Safe : Family 1 12 odd12Group1 := appendFamilies odd12Part002Safe odd12Part003Safe

private def odd12Group2 := odd12Group0 ++ odd12Group1
private theorem odd12Group2Safe : Family 1 12 odd12Group2 := appendFamilies odd12Group0Safe odd12Group1Safe

private def odd12Group3 := odd12Part004 ++ odd12Part005
private theorem odd12Group3Safe : Family 1 12 odd12Group3 := appendFamilies odd12Part004Safe odd12Part005Safe

private def odd12Group4 := odd12Part006 ++ odd12Part007
private theorem odd12Group4Safe : Family 1 12 odd12Group4 := appendFamilies odd12Part006Safe odd12Part007Safe

private def odd12Group5 := odd12Group3 ++ odd12Group4
private theorem odd12Group5Safe : Family 1 12 odd12Group5 := appendFamilies odd12Group3Safe odd12Group4Safe

private def odd12Group6 := odd12Group2 ++ odd12Group5
private theorem odd12Group6Safe : Family 1 12 odd12Group6 := appendFamilies odd12Group2Safe odd12Group5Safe

private def odd12Group7 := odd12Part008 ++ odd12Part009
private theorem odd12Group7Safe : Family 1 12 odd12Group7 := appendFamilies odd12Part008Safe odd12Part009Safe

private def odd12Group8 := odd12Part010 ++ odd12Part011
private theorem odd12Group8Safe : Family 1 12 odd12Group8 := appendFamilies odd12Part010Safe odd12Part011Safe

private def odd12Group9 := odd12Group7 ++ odd12Group8
private theorem odd12Group9Safe : Family 1 12 odd12Group9 := appendFamilies odd12Group7Safe odd12Group8Safe

private def odd12Group10 := odd12Part012 ++ odd12Part013
private theorem odd12Group10Safe : Family 1 12 odd12Group10 := appendFamilies odd12Part012Safe odd12Part013Safe

private def odd12Group11 := odd12Part014 ++ odd12Part015
private theorem odd12Group11Safe : Family 1 12 odd12Group11 := appendFamilies odd12Part014Safe odd12Part015Safe

private def odd12Group12 := odd12Group10 ++ odd12Group11
private theorem odd12Group12Safe : Family 1 12 odd12Group12 := appendFamilies odd12Group10Safe odd12Group11Safe

private def odd12Group13 := odd12Group9 ++ odd12Group12
private theorem odd12Group13Safe : Family 1 12 odd12Group13 := appendFamilies odd12Group9Safe odd12Group12Safe

private def odd12Group14 := odd12Group6 ++ odd12Group13
private theorem odd12Group14Safe : Family 1 12 odd12Group14 := appendFamilies odd12Group6Safe odd12Group13Safe

private def odd12Group15 := odd12Part016 ++ odd12Part017
private theorem odd12Group15Safe : Family 1 12 odd12Group15 := appendFamilies odd12Part016Safe odd12Part017Safe

private def odd12Group16 := odd12Part018 ++ odd12Part019
private theorem odd12Group16Safe : Family 1 12 odd12Group16 := appendFamilies odd12Part018Safe odd12Part019Safe

private def odd12Group17 := odd12Group15 ++ odd12Group16
private theorem odd12Group17Safe : Family 1 12 odd12Group17 := appendFamilies odd12Group15Safe odd12Group16Safe

private def odd12Group18 := odd12Part020 ++ odd12Part021
private theorem odd12Group18Safe : Family 1 12 odd12Group18 := appendFamilies odd12Part020Safe odd12Part021Safe

private def odd12Group19 := odd12Part022 ++ odd12Part023
private theorem odd12Group19Safe : Family 1 12 odd12Group19 := appendFamilies odd12Part022Safe odd12Part023Safe

private def odd12Group20 := odd12Group18 ++ odd12Group19
private theorem odd12Group20Safe : Family 1 12 odd12Group20 := appendFamilies odd12Group18Safe odd12Group19Safe

private def odd12Group21 := odd12Group17 ++ odd12Group20
private theorem odd12Group21Safe : Family 1 12 odd12Group21 := appendFamilies odd12Group17Safe odd12Group20Safe

private def odd12Group22 := odd12Part024 ++ odd12Part025
private theorem odd12Group22Safe : Family 1 12 odd12Group22 := appendFamilies odd12Part024Safe odd12Part025Safe

private def odd12Group23 := odd12Part026 ++ odd12Part027
private theorem odd12Group23Safe : Family 1 12 odd12Group23 := appendFamilies odd12Part026Safe odd12Part027Safe

private def odd12Group24 := odd12Group22 ++ odd12Group23
private theorem odd12Group24Safe : Family 1 12 odd12Group24 := appendFamilies odd12Group22Safe odd12Group23Safe

private def odd12Group25 := odd12Part028 ++ odd12Part029
private theorem odd12Group25Safe : Family 1 12 odd12Group25 := appendFamilies odd12Part028Safe odd12Part029Safe

private def odd12Group26 := odd12Part031 ++ odd12Part032
private theorem odd12Group26Safe : Family 1 12 odd12Group26 := appendFamilies odd12Part031Safe odd12Part032Safe

private def odd12Group27 := odd12Part030 ++ odd12Group26
private theorem odd12Group27Safe : Family 1 12 odd12Group27 := appendFamilies odd12Part030Safe odd12Group26Safe

private def odd12Group28 := odd12Group25 ++ odd12Group27
private theorem odd12Group28Safe : Family 1 12 odd12Group28 := appendFamilies odd12Group25Safe odd12Group27Safe

private def odd12Group29 := odd12Group24 ++ odd12Group28
private theorem odd12Group29Safe : Family 1 12 odd12Group29 := appendFamilies odd12Group24Safe odd12Group28Safe

private def odd12Group30 := odd12Group21 ++ odd12Group29
private theorem odd12Group30Safe : Family 1 12 odd12Group30 := appendFamilies odd12Group21Safe odd12Group29Safe

private def odd12Group31 := odd12Group14 ++ odd12Group30
private theorem odd12Group31Safe : Family 1 12 odd12Group31 := appendFamilies odd12Group14Safe odd12Group30Safe

private def odd12Group32 := odd12Part033 ++ odd12Part034
private theorem odd12Group32Safe : Family 1 12 odd12Group32 := appendFamilies odd12Part033Safe odd12Part034Safe

private def odd12Group33 := odd12Part035 ++ odd12Part036
private theorem odd12Group33Safe : Family 1 12 odd12Group33 := appendFamilies odd12Part035Safe odd12Part036Safe

private def odd12Group34 := odd12Group32 ++ odd12Group33
private theorem odd12Group34Safe : Family 1 12 odd12Group34 := appendFamilies odd12Group32Safe odd12Group33Safe

private def odd12Group35 := odd12Part037 ++ odd12Part038
private theorem odd12Group35Safe : Family 1 12 odd12Group35 := appendFamilies odd12Part037Safe odd12Part038Safe

private def odd12Group36 := odd12Part039 ++ odd12Part040
private theorem odd12Group36Safe : Family 1 12 odd12Group36 := appendFamilies odd12Part039Safe odd12Part040Safe

private def odd12Group37 := odd12Group35 ++ odd12Group36
private theorem odd12Group37Safe : Family 1 12 odd12Group37 := appendFamilies odd12Group35Safe odd12Group36Safe

private def odd12Group38 := odd12Group34 ++ odd12Group37
private theorem odd12Group38Safe : Family 1 12 odd12Group38 := appendFamilies odd12Group34Safe odd12Group37Safe

private def odd12Group39 := odd12Part041 ++ odd12Part042
private theorem odd12Group39Safe : Family 1 12 odd12Group39 := appendFamilies odd12Part041Safe odd12Part042Safe

private def odd12Group40 := odd12Part043 ++ odd12Part044
private theorem odd12Group40Safe : Family 1 12 odd12Group40 := appendFamilies odd12Part043Safe odd12Part044Safe

private def odd12Group41 := odd12Group39 ++ odd12Group40
private theorem odd12Group41Safe : Family 1 12 odd12Group41 := appendFamilies odd12Group39Safe odd12Group40Safe

private def odd12Group42 := odd12Part045 ++ odd12Part046
private theorem odd12Group42Safe : Family 1 12 odd12Group42 := appendFamilies odd12Part045Safe odd12Part046Safe

private def odd12Group43 := odd12Part047 ++ odd12Part048
private theorem odd12Group43Safe : Family 1 12 odd12Group43 := appendFamilies odd12Part047Safe odd12Part048Safe

private def odd12Group44 := odd12Group42 ++ odd12Group43
private theorem odd12Group44Safe : Family 1 12 odd12Group44 := appendFamilies odd12Group42Safe odd12Group43Safe

private def odd12Group45 := odd12Group41 ++ odd12Group44
private theorem odd12Group45Safe : Family 1 12 odd12Group45 := appendFamilies odd12Group41Safe odd12Group44Safe

private def odd12Group46 := odd12Group38 ++ odd12Group45
private theorem odd12Group46Safe : Family 1 12 odd12Group46 := appendFamilies odd12Group38Safe odd12Group45Safe

private def odd12Group47 := odd12Part049 ++ odd12Part050
private theorem odd12Group47Safe : Family 1 12 odd12Group47 := appendFamilies odd12Part049Safe odd12Part050Safe

private def odd12Group48 := odd12Part051 ++ odd12Part052
private theorem odd12Group48Safe : Family 1 12 odd12Group48 := appendFamilies odd12Part051Safe odd12Part052Safe

private def odd12Group49 := odd12Group47 ++ odd12Group48
private theorem odd12Group49Safe : Family 1 12 odd12Group49 := appendFamilies odd12Group47Safe odd12Group48Safe

private def odd12Group50 := odd12Part053 ++ odd12Part054
private theorem odd12Group50Safe : Family 1 12 odd12Group50 := appendFamilies odd12Part053Safe odd12Part054Safe

private def odd12Group51 := odd12Part055 ++ odd12Part056
private theorem odd12Group51Safe : Family 1 12 odd12Group51 := appendFamilies odd12Part055Safe odd12Part056Safe

private def odd12Group52 := odd12Group50 ++ odd12Group51
private theorem odd12Group52Safe : Family 1 12 odd12Group52 := appendFamilies odd12Group50Safe odd12Group51Safe

private def odd12Group53 := odd12Group49 ++ odd12Group52
private theorem odd12Group53Safe : Family 1 12 odd12Group53 := appendFamilies odd12Group49Safe odd12Group52Safe

private def odd12Group54 := odd12Part057 ++ odd12Part058
private theorem odd12Group54Safe : Family 1 12 odd12Group54 := appendFamilies odd12Part057Safe odd12Part058Safe

private def odd12Group55 := odd12Part059 ++ odd12Part060
private theorem odd12Group55Safe : Family 1 12 odd12Group55 := appendFamilies odd12Part059Safe odd12Part060Safe

private def odd12Group56 := odd12Group54 ++ odd12Group55
private theorem odd12Group56Safe : Family 1 12 odd12Group56 := appendFamilies odd12Group54Safe odd12Group55Safe

private def odd12Group57 := odd12Part061 ++ odd12Part062
private theorem odd12Group57Safe : Family 1 12 odd12Group57 := appendFamilies odd12Part061Safe odd12Part062Safe

private def odd12Group58 := odd12Part064 ++ odd12Part065
private theorem odd12Group58Safe : Family 1 12 odd12Group58 := appendFamilies odd12Part064Safe odd12Part065Safe

private def odd12Group59 := odd12Part063 ++ odd12Group58
private theorem odd12Group59Safe : Family 1 12 odd12Group59 := appendFamilies odd12Part063Safe odd12Group58Safe

private def odd12Group60 := odd12Group57 ++ odd12Group59
private theorem odd12Group60Safe : Family 1 12 odd12Group60 := appendFamilies odd12Group57Safe odd12Group59Safe

private def odd12Group61 := odd12Group56 ++ odd12Group60
private theorem odd12Group61Safe : Family 1 12 odd12Group61 := appendFamilies odd12Group56Safe odd12Group60Safe

private def odd12Group62 := odd12Group53 ++ odd12Group61
private theorem odd12Group62Safe : Family 1 12 odd12Group62 := appendFamilies odd12Group53Safe odd12Group61Safe

private def odd12Group63 := odd12Group46 ++ odd12Group62
private theorem odd12Group63Safe : Family 1 12 odd12Group63 := appendFamilies odd12Group46Safe odd12Group62Safe

private def odd12Group64 := odd12Group31 ++ odd12Group63
private theorem odd12Group64Safe : Family 1 12 odd12Group64 := appendFamilies odd12Group31Safe odd12Group63Safe

private def odd12Group65 := odd12Part066 ++ odd12Part067
private theorem odd12Group65Safe : Family 1 12 odd12Group65 := appendFamilies odd12Part066Safe odd12Part067Safe

private def odd12Group66 := odd12Part068 ++ odd12Part069
private theorem odd12Group66Safe : Family 1 12 odd12Group66 := appendFamilies odd12Part068Safe odd12Part069Safe

private def odd12Group67 := odd12Group65 ++ odd12Group66
private theorem odd12Group67Safe : Family 1 12 odd12Group67 := appendFamilies odd12Group65Safe odd12Group66Safe

private def odd12Group68 := odd12Part070 ++ odd12Part071
private theorem odd12Group68Safe : Family 1 12 odd12Group68 := appendFamilies odd12Part070Safe odd12Part071Safe

private def odd12Group69 := odd12Part072 ++ odd12Part073
private theorem odd12Group69Safe : Family 1 12 odd12Group69 := appendFamilies odd12Part072Safe odd12Part073Safe

private def odd12Group70 := odd12Group68 ++ odd12Group69
private theorem odd12Group70Safe : Family 1 12 odd12Group70 := appendFamilies odd12Group68Safe odd12Group69Safe

private def odd12Group71 := odd12Group67 ++ odd12Group70
private theorem odd12Group71Safe : Family 1 12 odd12Group71 := appendFamilies odd12Group67Safe odd12Group70Safe

private def odd12Group72 := odd12Part074 ++ odd12Part075
private theorem odd12Group72Safe : Family 1 12 odd12Group72 := appendFamilies odd12Part074Safe odd12Part075Safe

private def odd12Group73 := odd12Part076 ++ odd12Part077
private theorem odd12Group73Safe : Family 1 12 odd12Group73 := appendFamilies odd12Part076Safe odd12Part077Safe

private def odd12Group74 := odd12Group72 ++ odd12Group73
private theorem odd12Group74Safe : Family 1 12 odd12Group74 := appendFamilies odd12Group72Safe odd12Group73Safe

private def odd12Group75 := odd12Part078 ++ odd12Part079
private theorem odd12Group75Safe : Family 1 12 odd12Group75 := appendFamilies odd12Part078Safe odd12Part079Safe

private def odd12Group76 := odd12Part080 ++ odd12Part081
private theorem odd12Group76Safe : Family 1 12 odd12Group76 := appendFamilies odd12Part080Safe odd12Part081Safe

private def odd12Group77 := odd12Group75 ++ odd12Group76
private theorem odd12Group77Safe : Family 1 12 odd12Group77 := appendFamilies odd12Group75Safe odd12Group76Safe

private def odd12Group78 := odd12Group74 ++ odd12Group77
private theorem odd12Group78Safe : Family 1 12 odd12Group78 := appendFamilies odd12Group74Safe odd12Group77Safe

private def odd12Group79 := odd12Group71 ++ odd12Group78
private theorem odd12Group79Safe : Family 1 12 odd12Group79 := appendFamilies odd12Group71Safe odd12Group78Safe

private def odd12Group80 := odd12Part082 ++ odd12Part083
private theorem odd12Group80Safe : Family 1 12 odd12Group80 := appendFamilies odd12Part082Safe odd12Part083Safe

private def odd12Group81 := odd12Part084 ++ odd12Part085
private theorem odd12Group81Safe : Family 1 12 odd12Group81 := appendFamilies odd12Part084Safe odd12Part085Safe

private def odd12Group82 := odd12Group80 ++ odd12Group81
private theorem odd12Group82Safe : Family 1 12 odd12Group82 := appendFamilies odd12Group80Safe odd12Group81Safe

private def odd12Group83 := odd12Part086 ++ odd12Part087
private theorem odd12Group83Safe : Family 1 12 odd12Group83 := appendFamilies odd12Part086Safe odd12Part087Safe

private def odd12Group84 := odd12Part088 ++ odd12Part089
private theorem odd12Group84Safe : Family 1 12 odd12Group84 := appendFamilies odd12Part088Safe odd12Part089Safe

private def odd12Group85 := odd12Group83 ++ odd12Group84
private theorem odd12Group85Safe : Family 1 12 odd12Group85 := appendFamilies odd12Group83Safe odd12Group84Safe

private def odd12Group86 := odd12Group82 ++ odd12Group85
private theorem odd12Group86Safe : Family 1 12 odd12Group86 := appendFamilies odd12Group82Safe odd12Group85Safe

private def odd12Group87 := odd12Part090 ++ odd12Part091
private theorem odd12Group87Safe : Family 1 12 odd12Group87 := appendFamilies odd12Part090Safe odd12Part091Safe

private def odd12Group88 := odd12Part092 ++ odd12Part093
private theorem odd12Group88Safe : Family 1 12 odd12Group88 := appendFamilies odd12Part092Safe odd12Part093Safe

private def odd12Group89 := odd12Group87 ++ odd12Group88
private theorem odd12Group89Safe : Family 1 12 odd12Group89 := appendFamilies odd12Group87Safe odd12Group88Safe

private def odd12Group90 := odd12Part094 ++ odd12Part095
private theorem odd12Group90Safe : Family 1 12 odd12Group90 := appendFamilies odd12Part094Safe odd12Part095Safe

private def odd12Group91 := odd12Part097 ++ odd12Part098
private theorem odd12Group91Safe : Family 1 12 odd12Group91 := appendFamilies odd12Part097Safe odd12Part098Safe

private def odd12Group92 := odd12Part096 ++ odd12Group91
private theorem odd12Group92Safe : Family 1 12 odd12Group92 := appendFamilies odd12Part096Safe odd12Group91Safe

private def odd12Group93 := odd12Group90 ++ odd12Group92
private theorem odd12Group93Safe : Family 1 12 odd12Group93 := appendFamilies odd12Group90Safe odd12Group92Safe

private def odd12Group94 := odd12Group89 ++ odd12Group93
private theorem odd12Group94Safe : Family 1 12 odd12Group94 := appendFamilies odd12Group89Safe odd12Group93Safe

private def odd12Group95 := odd12Group86 ++ odd12Group94
private theorem odd12Group95Safe : Family 1 12 odd12Group95 := appendFamilies odd12Group86Safe odd12Group94Safe

private def odd12Group96 := odd12Group79 ++ odd12Group95
private theorem odd12Group96Safe : Family 1 12 odd12Group96 := appendFamilies odd12Group79Safe odd12Group95Safe

private def odd12Group97 := odd12Part099 ++ odd12Part100
private theorem odd12Group97Safe : Family 1 12 odd12Group97 := appendFamilies odd12Part099Safe odd12Part100Safe

private def odd12Group98 := odd12Part101 ++ odd12Part102
private theorem odd12Group98Safe : Family 1 12 odd12Group98 := appendFamilies odd12Part101Safe odd12Part102Safe

private def odd12Group99 := odd12Group97 ++ odd12Group98
private theorem odd12Group99Safe : Family 1 12 odd12Group99 := appendFamilies odd12Group97Safe odd12Group98Safe

private def odd12Group100 := odd12Part103 ++ odd12Part104
private theorem odd12Group100Safe : Family 1 12 odd12Group100 := appendFamilies odd12Part103Safe odd12Part104Safe

private def odd12Group101 := odd12Part105 ++ odd12Part106
private theorem odd12Group101Safe : Family 1 12 odd12Group101 := appendFamilies odd12Part105Safe odd12Part106Safe

private def odd12Group102 := odd12Group100 ++ odd12Group101
private theorem odd12Group102Safe : Family 1 12 odd12Group102 := appendFamilies odd12Group100Safe odd12Group101Safe

private def odd12Group103 := odd12Group99 ++ odd12Group102
private theorem odd12Group103Safe : Family 1 12 odd12Group103 := appendFamilies odd12Group99Safe odd12Group102Safe

private def odd12Group104 := odd12Part107 ++ odd12Part108
private theorem odd12Group104Safe : Family 1 12 odd12Group104 := appendFamilies odd12Part107Safe odd12Part108Safe

private def odd12Group105 := odd12Part109 ++ odd12Part110
private theorem odd12Group105Safe : Family 1 12 odd12Group105 := appendFamilies odd12Part109Safe odd12Part110Safe

private def odd12Group106 := odd12Group104 ++ odd12Group105
private theorem odd12Group106Safe : Family 1 12 odd12Group106 := appendFamilies odd12Group104Safe odd12Group105Safe

private def odd12Group107 := odd12Part111 ++ odd12Part112
private theorem odd12Group107Safe : Family 1 12 odd12Group107 := appendFamilies odd12Part111Safe odd12Part112Safe

private def odd12Group108 := odd12Part114 ++ odd12Part115
private theorem odd12Group108Safe : Family 1 12 odd12Group108 := appendFamilies odd12Part114Safe odd12Part115Safe

private def odd12Group109 := odd12Part113 ++ odd12Group108
private theorem odd12Group109Safe : Family 1 12 odd12Group109 := appendFamilies odd12Part113Safe odd12Group108Safe

private def odd12Group110 := odd12Group107 ++ odd12Group109
private theorem odd12Group110Safe : Family 1 12 odd12Group110 := appendFamilies odd12Group107Safe odd12Group109Safe

private def odd12Group111 := odd12Group106 ++ odd12Group110
private theorem odd12Group111Safe : Family 1 12 odd12Group111 := appendFamilies odd12Group106Safe odd12Group110Safe

private def odd12Group112 := odd12Group103 ++ odd12Group111
private theorem odd12Group112Safe : Family 1 12 odd12Group112 := appendFamilies odd12Group103Safe odd12Group111Safe

private def odd12Group113 := odd12Part116 ++ odd12Part117
private theorem odd12Group113Safe : Family 1 12 odd12Group113 := appendFamilies odd12Part116Safe odd12Part117Safe

private def odd12Group114 := odd12Part118 ++ odd12Part119
private theorem odd12Group114Safe : Family 1 12 odd12Group114 := appendFamilies odd12Part118Safe odd12Part119Safe

private def odd12Group115 := odd12Group113 ++ odd12Group114
private theorem odd12Group115Safe : Family 1 12 odd12Group115 := appendFamilies odd12Group113Safe odd12Group114Safe

private def odd12Group116 := odd12Part120 ++ odd12Part121
private theorem odd12Group116Safe : Family 1 12 odd12Group116 := appendFamilies odd12Part120Safe odd12Part121Safe

private def odd12Group117 := odd12Part122 ++ odd12Part123
private theorem odd12Group117Safe : Family 1 12 odd12Group117 := appendFamilies odd12Part122Safe odd12Part123Safe

private def odd12Group118 := odd12Group116 ++ odd12Group117
private theorem odd12Group118Safe : Family 1 12 odd12Group118 := appendFamilies odd12Group116Safe odd12Group117Safe

private def odd12Group119 := odd12Group115 ++ odd12Group118
private theorem odd12Group119Safe : Family 1 12 odd12Group119 := appendFamilies odd12Group115Safe odd12Group118Safe

private def odd12Group120 := odd12Part124 ++ odd12Part125
private theorem odd12Group120Safe : Family 1 12 odd12Group120 := appendFamilies odd12Part124Safe odd12Part125Safe

private def odd12Group121 := odd12Part126 ++ odd12Part127
private theorem odd12Group121Safe : Family 1 12 odd12Group121 := appendFamilies odd12Part126Safe odd12Part127Safe

private def odd12Group122 := odd12Group120 ++ odd12Group121
private theorem odd12Group122Safe : Family 1 12 odd12Group122 := appendFamilies odd12Group120Safe odd12Group121Safe

private def odd12Group123 := odd12Part128 ++ odd12Part129
private theorem odd12Group123Safe : Family 1 12 odd12Group123 := appendFamilies odd12Part128Safe odd12Part129Safe

private def odd12Group124 := odd12Part131 ++ odd12Part132
private theorem odd12Group124Safe : Family 1 12 odd12Group124 := appendFamilies odd12Part131Safe odd12Part132Safe

private def odd12Group125 := odd12Part130 ++ odd12Group124
private theorem odd12Group125Safe : Family 1 12 odd12Group125 := appendFamilies odd12Part130Safe odd12Group124Safe

private def odd12Group126 := odd12Group123 ++ odd12Group125
private theorem odd12Group126Safe : Family 1 12 odd12Group126 := appendFamilies odd12Group123Safe odd12Group125Safe

private def odd12Group127 := odd12Group122 ++ odd12Group126
private theorem odd12Group127Safe : Family 1 12 odd12Group127 := appendFamilies odd12Group122Safe odd12Group126Safe

private def odd12Group128 := odd12Group119 ++ odd12Group127
private theorem odd12Group128Safe : Family 1 12 odd12Group128 := appendFamilies odd12Group119Safe odd12Group127Safe

private def odd12Group129 := odd12Group112 ++ odd12Group128
private theorem odd12Group129Safe : Family 1 12 odd12Group129 := appendFamilies odd12Group112Safe odd12Group128Safe

private def odd12Group130 := odd12Group96 ++ odd12Group129
private theorem odd12Group130Safe : Family 1 12 odd12Group130 := appendFamilies odd12Group96Safe odd12Group129Safe

private def odd12Group131 := odd12Group64 ++ odd12Group130
private theorem odd12Group131Safe : Family 1 12 odd12Group131 := appendFamilies odd12Group64Safe odd12Group130Safe

private def odd12 := odd12Group131
private theorem odd12Safe : Family 1 12 odd12 := odd12Group131Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd12Complete : validMasks 22 12 = SparseEnumeration.sparseListed (odd12.map Profile.word) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem evenLimit : search 23 0 [] 15 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem oddLimit : search 22 0 [] 14 = false := by decide +kernel

theorem classify24 {s : Nat → Bool} (free : Free s 45) (total : 24 ≤ count s 0 45) : Classified s := by
  have split := count_halves s
  have even : count (part s 0) 0 23 ≤ 14 :=
    upper_of_search evenLimit (restricted free 0 23 (fun i h => by omega))
  have odd : count (part s 1) 0 22 ≤ 13 :=
    upper_of_search oddLimit (restricted free 1 22 (fun i h => by omega))
  by_cases high : 13 ≤ count (part s 0) 0 23
  · rcases (show count (part s 0) 0 23 = 13 ∨ count (part s 0) 0 23 = 14 by omega) with h | h
    · exact family_classifies free 0 13 11 (by decide) even13 even13Complete even13Safe h
        (by change 11 ≤ count (part s 1) 0 22; omega)
    · exact family_classifies free 0 14 10 (by decide) even14 even14Complete even14Safe h
        (by change 10 ≤ count (part s 1) 0 22; omega)
  · by_cases large : count (part s 1) 0 22 = 13
    · exact family_classifies free 1 13 11 (by decide) odd13 odd13Complete odd13Safe large
        (by change 11 ≤ count (part s 0) 0 23; omega)
    · have eq : count (part s 1) 0 22 = 12 := by omega
      exact family_classifies free 1 12 12 (by decide) odd12 odd12Complete odd12Safe eq
        (by change 12 ≤ count (part s 0) 0 23; omega)

private theorem no_right_seventeen {s : Nat → Bool} (free : Free s 90) {fixed program : Nat}
    (left : Known s 45 fixed)
    (checked : evaluate 90 fixed 17 (List.range' 45 45) (fun _ => false) program = true) :
    count s 45 45 ≤ 16 := by
  apply Nat.le_of_not_lt
  intro high
  have below : Known s 90 fixed := fun i on => ⟨by have h := (left i on).1; omega, (left i on).2⟩
  have inside (i : Nat) (h : i ∈ List.range' 45 45) : i < 90 := (List.mem_range'_1.mp h).2
  obtain ⟨_,_,bad⟩ := evaluate_sound free below inside
    (by rw [natural_count]; omega : 17 ≤ (List.range' 45 45).countP s) checked
  exact Bool.noConfusion bad

private def rightPlan1 : Nat := 0x17a09d07202ef1c7c1660af05882b41560a9052828c14209d04d825c12a091045823c11a08702d81840be05d03181940ce06d03981a40e2083037820410a07d03d
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rightPlan1Empty : evaluate 90 31804531573431 17 (List.range' 45 45) (fun _ => false) rightPlan1 = true := by
  decide +kernel

private def rightPlan2 : Nat := 0x15b41660b105682a41560a7052828c14209f04e826c13209704a824411a093044823c11608702e817c0b6065030819c0c607103681a40f208503e81bc0d608103981dc0ea07b03f
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rightPlan2Empty : evaluate 90 32608170874599 17 (List.range' 45 45) (fun _ => false) rightPlan2 = true := by
  decide +kernel

private def saturated (word : Nat) : Bool :=
  (List.range 45).all (fun j => word.testBit j || !clean 45 (word ||| 2^j))

private theorem count_agrees (s t : Nat → Bool) (start width : Nat)
    (agree : ∀ j, start ≤ j → j < start+width → s j = t j) :
    count s start width = count t start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    simp only [count, agree start (Nat.le_refl _) (by omega)]
    rw [ih (start+1) (fun j lo hi => agree j (by omega) (by omega))]

private theorem size_of_saturated {s : Nat → Bool} {word : Nat} (free : Free s 45)
    (known : Known s 45 word) (full : saturated word = true)
    (size : count word.testBit 0 45 = 24) : count s 0 45 = 24 := by
  refine (count_agrees s word.testBit 0 45 ?_).trans size
  intro j _ within
  have inside : j < 45 := by omega
  cases bit : word.testBit j with
  | true => exact (known j bit).2
  | false =>
    have tested := List.all_eq_true.mp full j (List.mem_range.mpr inside)
    cases on : s j with
    | false => rfl
    | true =>
      have pass := clean_of_known free (extend_known known inside on)
      simp [bit, pass] at tested

theorem dense24 {s : Nat → Bool} (free : Free s 90) (large : 24 ≤ count s 0 45) :
    count s 0 45 = 24 ∧ count s 45 45 ≤ 16 := by
  have half : Free s 45 := by
    intro a d pos length
    exact free a d pos (by omega)
  rcases classify24 half large with first | second
  · exact ⟨size_of_saturated half first (by decide +kernel) (by decide +kernel),
      no_right_seventeen free first rightPlan1Empty⟩
  · exact ⟨size_of_saturated half second (by decide +kernel) (by decide +kernel),
      no_right_seventeen free second rightPlan2Empty⟩

end OMA.Erdos142Dense24

open OMA.Erdos142Physical.FourTermInterval OMA.Erdos142Physical.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H4 := by
  intro T inside free
  let s := selected T
  have legal : Free s 90 := selected_free free 90
  obtain ⟨left,right⟩ := half_counts inside
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  change 24 ≤ max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card →
    max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card = 24 ∧
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card ≤ 16
  rw [←left,←right]
  intro large
  rcases le_total (count s 0 45) (count s 45 45) with lr | rl
  · rw [max_eq_right lr] at large
    rw [max_eq_right lr, min_eq_left lr]
    have swapL : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have swapR : count (backwards s) 45 45 = count s 0 45 := backwards_count s 45 45 (by decide)
    have swapped := OMA.Erdos142Dense24.dense24 (backwards_free legal) (swapL.symm ▸ large)
    rwa [swapL, swapR] at swapped
  · rw [max_eq_left rl] at large
    rw [max_eq_left rl, min_eq_right rl]
    exact OMA.Erdos142Dense24.dense24 legal large
