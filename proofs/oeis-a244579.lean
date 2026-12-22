import OMAStatements.S_oeis_a244579
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

-- Problem: oeis-a244579 (OEIS A244579: the symmetric representation of sigma(k) has as many parts
-- as k has divisors exactly when k has as many 2-dense sublists of divisors as divisors).
-- Upstream: statements/oeis-a244579.lean (declaration OMA.S_oeis_a244579.main)
-- Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.
-- A shorter proof. Its text is that of my proof of oeis-a280107, whose statement has the same
-- definitions, with the names and the last theorem changed: for every n >= 1,
-- srsNumParts n = numTwoDenseSublists n (parts_eq), and the statement follows at once.
-- That proof was written without reading the file replaced here.
-- Earlier work: the OEIS entry (O. E. Pol, 2014) gives the statement as a conjecture of Pol
-- (19 Mar 2026). A comment by H. F. W. Hoft on the sibling entry A280107 (9 Nov 2026) says that
-- the number of parts equals the number of 2-dense sublists of divisors by theorems linked from
-- A384149. Those theorems were not read for this file. No new mathematics is claimed.
--
-- Outline. Fix n >= 1, put r = srsRowLen n and w k = srsLegWidth n k.
--   1. le_rowLen, leg_pos: k <= r exactly when k (k + 1) <= 2 n, and every leg 1..r has
--      positive length.
--   2. term_eq, width: the k-th term of the alternating sum is [k | n] - [k even and k/2 | n],
--      so for k <= 2 n the width w k is the number of divisors x of n with x <= k < 2 x.
--   3. start_iff, end_iff: a run of positive widths starts at k exactly when k | n and 2 x < k
--      for every divisor x < k; it ends at k exactly when k + 1 = 2 a with a | n and 2 a < y
--      for every divisor y > a.
--   4. cpr_append .. cpr_range, starts_ends, parts_count: the width list is the half list h
--      followed by its reverse without the first element, and h repeats w 1, .., w r, each a
--      positive number of times. So the number of parts is the number of run starts at legs
--      k <= r plus the number of run ends at legs k < r.
--   5. mirror, big_iff: for b a = n, b satisfies the start condition exactly when a satisfies
--      the end condition, and then b > r exactly when 2 a <= r. So the run ends at legs < r
--      correspond to the divisors b > r with the start condition (b goes to 2 (n / b) - 1).
--   6. gaps, dense_eq, dense_card: 1 + the number of gaps 2 a < b between neighbouring divisors
--      is the number of divisors b with 2 x < b for every divisor x < b.
--   7. parts_eq: both sides count the divisors with the start condition.

namespace OMAProofA244579

open Finset OMA.S_oeis_a244579

/-- The state of the run counter after reading `l`: whether its last entry is positive. -/
def st (b : Bool) (l : List ℤ) : Bool := l.foldl (fun _ x => decide (0 < x)) b

/-- The run counter read through an appended list. -/
theorem cpr_append (b : Bool) (l m : List ℤ) :
    countPosRunsAux b (l ++ m) = countPosRunsAux b l + countPosRunsAux (st b l) m := by
  induction l generalizing b with
  | nil => simp only [List.nil_append, countPosRunsAux, st, List.foldl_nil, zero_add]
  | cons x xs ih =>
    by_cases h : 0 < x <;>
      simp only [List.cons_append, countPosRunsAux, h, ↓reduceIte, ih, st, List.foldl_cons,
        decide_true, decide_false, Nat.add_assoc]

/-- Repeating the first entry does not change the number of runs. -/
theorem cpr_replicate (b : Bool) (c : ℕ) (x : ℤ) (t : List ℤ) :
    countPosRunsAux b (List.replicate (c + 1) x ++ t) = countPosRunsAux b (x :: t) := by
  induction c generalizing b with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append]
    by_cases h : 0 < x <;>
      simp only [countPosRunsAux, h, ↓reduceIte, ih, zero_add]

/-- The runs of a reversed list, read in the state left by `z`. -/
theorem cpr_rev (l : List ℤ) (z : ℤ) :
    countPosRunsAux (decide (0 < z)) l.reverse + (if 0 < z then 1 else 0) =
      countPosRunsAux false (l ++ [z]) := by
  induction l using List.reverseRecOn generalizing z with
  | nil =>
    by_cases h : 0 < z <;>
      simp only [h, decide_true, decide_false, List.reverse_nil, countPosRunsAux, ↓reduceIte,
        zero_add, add_zero, List.nil_append, Bool.false_eq_true]
  | append_singleton l y ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, cpr_append,
      ← ih y]
    by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
      simp only [countPosRunsAux, hy, hz, ↓reduceIte, decide_true, decide_false, zero_add,
        add_zero, st, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true]
    all_goals omega

/-- Runs of a nonempty list followed by its reverse without the first element. -/
theorem cpr_pal (l : List ℤ) (z : ℤ) :
    countPosRunsAux false ((l ++ [z]) ++ (l ++ [z]).reverse.tail) + (if 0 < z then 1 else 0) =
      2 * countPosRunsAux false (l ++ [z]) := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons,
    cpr_append, ← cpr_rev l z]
  have : st false (l ++ [z]) = decide (0 < z) := by
    simp only [st, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [this]
  omega

/-- Repeating each entry a positive number of times does not change the runs. -/
theorem cpr_stutter (b : Bool) (f : ℕ → ℕ) (g : ℕ → ℤ) (l : List ℕ)
    (hf : ∀ i ∈ l, 1 ≤ f i) :
    countPosRunsAux b ((l.map fun i => List.replicate (f i) (g i)).flatten) =
      countPosRunsAux b (l.map g) := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨c, hc⟩ : ∃ c, f a = c + 1 :=
      ⟨f a - 1, by have := hf a List.mem_cons_self; omega⟩
    have ih' := fun b => ih b fun i hi => hf i (List.mem_cons_of_mem _ hi)
    rw [List.map_cons, List.flatten_cons, hc, cpr_replicate, List.map_cons]
    simp only [countPosRunsAux, ih']

/-- Runs among `g 1, …, g n` are counted by their left ends. -/
theorem cpr_range (g : ℕ → ℤ) (h0 : ¬ 0 < g 0) (n : ℕ) :
    countPosRunsAux false ((List.range n).map fun i => g (i + 1)) =
        ((Icc 1 n).filter fun k => 0 < g k ∧ ¬ 0 < g (k - 1)).card ∧
      st false ((List.range n).map fun i => g (i + 1)) = decide (0 < g n) := by
  induction n with
  | zero =>
    rw [Icc_eq_empty (by omega : ¬ 1 ≤ 0)]
    exact ⟨rfl, (decide_eq_false h0).symm⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, cpr_append, ih.1, ih.2]
    constructor
    · have e : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext k
        simp only [mem_insert, mem_Icc]
        omega
      rw [e, filter_insert]
      by_cases a : 0 < g (n + 1) <;> by_cases c : 0 < g n <;>
        simp only [not_lt, c, a, decide_true, decide_false, List.map_cons, List.map_nil,
          countPosRunsAux, ↓reduceIte, Bool.false_eq_true, add_zero, add_tsub_cancel_right,
          not_true_eq_false, not_false_eq_true, and_false, and_self, and_true, mem_filter, mem_Icc,
          le_add_iff_nonneg_left, zero_le, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero,
          true_and, false_and, card_insert_of_notMem]
    · simp only [st, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]

/-- `srsRowLen n` is the largest `k` with `k (k + 1) ≤ 2 n`. -/
theorem le_rowLen (n k : ℕ) : k ≤ srsRowLen n ↔ k * (k + 1) ≤ 2 * n := by
  have e : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
  have s := @Nat.le_sqrt (2 * k + 1) (8 * n + 1)
  have := Nat.sqrt_pos.2 (show 0 < 8 * n + 1 by omega)
  unfold srsRowLen
  omega

/-- Every leg `1, …, srsRowLen n` has positive length. -/
theorem leg_pos (n k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ srsRowLen n) :
    1 ≤ srsLegTail n k - srsLegTail n (k + 1) := by
  have a := (le_rowLen n k).1 hk
  have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  unfold srsLegTail
  rw [if_pos ⟨h1, a⟩]
  split_ifs with b
  · have := Nat.div_le_div_left (a := 2 * (n + 1) - (k + 1) * (k + 1 + 1) + 2 * (k + 1) - 1)
      (show 2 * k ≤ 2 * (k + 1) by omega) (show 0 < 2 * k by omega)
    rw [show 2 * (n + 1) - k * (k + 1) + 2 * k - 1 =
      2 * (n + 1) - (k + 1) * (k + 1 + 1) + 2 * (k + 1) - 1 + 2 * k by omega,
      Nat.add_div_right _ (by omega)]
    omega
  · have := Nat.div_pos (show 2 * k ≤ 2 * (n + 1) - k * (k + 1) + 2 * k - 1 by omega)
      (show 0 < 2 * k by omega)
    omega

/-- For `1 ≤ h ≤ n`: `2 h` divides `n - h` exactly when `n / h` is an odd integer. -/
theorem even_dvd (n h : ℕ) (h1 : 1 ≤ h) (hn : h ≤ n) :
    2 * h ∣ n - h ↔ h ∣ n ∧ ¬ 2 * h ∣ n := by
  constructor
  · rintro ⟨t, ht⟩
    have e : n = h * (2 * t + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]; omega
    refine ⟨⟨_, e⟩, ?_⟩
    rintro ⟨s, hs⟩
    have := Nat.eq_of_mul_eq_mul_left h1
      (show h * (2 * t + 1) = h * (2 * s) by rw [← e, hs]; ring)
    omega
  · rintro ⟨⟨c, rfl⟩, h2⟩
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' c
    · exact absurd ⟨s, by ring⟩ h2
    · exact ⟨s, by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]; ring⟩

/-- The `i`-th term of the alternating sum defining the width. -/
theorem term_eq (n i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ 2 * n) :
    (if i % 2 = 1 then a237048 n i else -a237048 n i) =
      (if i ∣ n then 1 else 0) - (if 2 ∣ i ∧ i / 2 ∣ n then 1 else 0) := by
  unfold a237048
  by_cases ho : i % 2 = 1
  · rw [if_pos ho, if_pos ho, if_neg (fun x => by have := x.1; omega : ¬(2 ∣ i ∧ i / 2 ∣ n)),
      sub_zero]
  · obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    rw [if_neg ho, if_neg ho, Nat.mul_div_cancel_left h (by omega : 0 < 2),
      if_congr (even_dvd n h (by omega) (by omega)) rfl rfl,
      if_congr (and_iff_right ⟨h, rfl⟩ : 2 ∣ 2 * h ∧ h ∣ n ↔ h ∣ n) rfl rfl]
    by_cases a : h ∣ n
    · by_cases b : 2 * h ∣ n
      · rw [if_neg (fun x => x.2 b), if_pos b, if_pos a]; rfl
      · rw [if_pos ⟨a, b⟩, if_neg b, if_pos a]; rfl
    · rw [if_neg (fun x => a x.1), if_neg (fun x => a ((Nat.dvd_mul_left h 2).trans x)),
        if_neg a]
      rfl

/-- The width at leg `k` is the number of divisors `x` of `n` with `x ≤ k < 2 x`. -/
theorem width (n k : ℕ) (hk : k ≤ 2 * n) :
    srsLegWidth n k = (((Icc 1 k).filter fun x => x ∣ n ∧ k < 2 * x).card : ℤ) := by
  have h1 : ((Icc 1 k).filter fun i => 2 ∣ i ∧ i / 2 ∣ n).card =
      (((Icc 1 k).filter (· ∣ n)).filter fun x => 2 * x ≤ k).card := by
    symm
    refine card_bij (fun x _ => 2 * x) (fun x hx => ?_)
      (fun x _ y _ (h : 2 * x = 2 * y) => by omega) fun i hi => ?_
    · simp only [mem_filter, mem_Icc] at hx ⊢
      obtain ⟨⟨⟨a, _⟩, b⟩, c⟩ := hx
      exact ⟨⟨by omega, c⟩, Nat.dvd_mul_right ..,
        by rwa [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]⟩
    · simp only [mem_filter, mem_Icc] at hi
      obtain ⟨⟨a, b⟩, c, d⟩ := hi
      exact ⟨i / 2, mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, d⟩, by omega⟩,
        Nat.mul_div_cancel' c⟩
  have h2 := card_filter_add_card_filter_not (s := (Icc 1 k).filter (· ∣ n))
    (fun x => 2 * x ≤ k)
  have h3 : ((Icc 1 k).filter (· ∣ n)).filter (fun x => ¬ 2 * x ≤ k) =
      (Icc 1 k).filter fun x => x ∣ n ∧ k < 2 * x := by
    rw [filter_filter]; exact filter_congr fun x _ => by rw [not_le]
  rw [srsLegWidth,
    sum_congr rfl fun i hi => term_eq n i (mem_Icc.1 hi).1 ((mem_Icc.1 hi).2.trans hk),
    sum_sub_distrib, sum_boole, sum_boole, h1, ← h3, ← h2, Nat.cast_add, add_sub_cancel_left]

/-- The width at leg `k` is positive exactly when `n` has a divisor in `(k / 2, k]`. -/
theorem pos_iff (n k : ℕ) (hk : k ≤ 2 * n) :
    0 < srsLegWidth n k ↔ ∃ x, x ∣ n ∧ x ≤ k ∧ k < 2 * x := by
  rw [width n k hk, Int.natCast_pos, card_pos]
  constructor
  · rintro ⟨x, hx⟩
    simp only [mem_filter, mem_Icc] at hx
    exact ⟨x, hx.2.1, hx.1.2, hx.2.2⟩
  · rintro ⟨x, a, b, c⟩
    exact ⟨x, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, b⟩, a, c⟩⟩

/-- A run of positive widths starts at leg `k`. -/
theorem start_iff (n k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ 2 * n) :
    (0 < srsLegWidth n k ∧ ¬ 0 < srsLegWidth n (k - 1)) ↔
      k ∣ n ∧ ∀ x, x ∣ n → x < k → 2 * x < k := by
  rw [pos_iff n k hk, pos_iff n (k - 1) (by omega)]
  constructor
  · rintro ⟨⟨x, hx, h2, h3⟩, hn⟩
    obtain rfl : x = k := by
      by_contra
      exact hn ⟨x, hx, by omega, by omega⟩
    refine ⟨hx, fun y hy hlt => ?_⟩
    by_contra
    exact hn ⟨y, hy, by omega, by omega⟩
  · rintro ⟨hd, hall⟩
    refine ⟨⟨k, hd, le_rfl, by omega⟩, ?_⟩
    rintro ⟨y, hy, h2, h3⟩
    have := hall y hy (by omega)
    omega

/-- A run of positive widths ends at leg `k`. -/
theorem end_iff (n k : ℕ) (hk : k + 1 ≤ 2 * n) :
    (0 < srsLegWidth n k ∧ ¬ 0 < srsLegWidth n (k + 1)) ↔
      ∃ a, k + 1 = 2 * a ∧ a ∣ n ∧ ∀ y, y ∣ n → a < y → 2 * a < y := by
  rw [pos_iff n k (by omega), pos_iff n (k + 1) hk]
  constructor
  · rintro ⟨⟨x, hx, h2, h3⟩, hn⟩
    have e : k + 1 = 2 * x := by
      by_contra
      exact hn ⟨x, hx, by omega, by omega⟩
    refine ⟨x, e, hx, fun y hy hlt => ?_⟩
    by_contra
    exact hn ⟨y, hy, by omega, by omega⟩
  · rintro ⟨a, e, hd, hall⟩
    refine ⟨⟨a, hd, by omega, by omega⟩, ?_⟩
    rintro ⟨y, hy, h2, h3⟩
    have := hall y hy (by omega)
    omega

/-- If `b a = y x` and `c x < b` then `c a < y`. -/
theorem cross (a b x y c : ℕ) (ha : 0 < a) (h : b * a = y * x) (hc : c * x < b) : c * a < y := by
  by_contra q
  have h1 := Nat.mul_le_mul_right x (not_lt.1 q)
  have h2 := Nat.mul_lt_mul_of_pos_right hc ha
  rw [h, Nat.mul_right_comm] at h2
  omega

/-- For `b a = n`: every divisor below `b` is below `b / 2` exactly when every divisor above `a`
is above `2 a`. -/
theorem mirror (n a b : ℕ) (hn : 1 ≤ n) (h : b * a = n) :
    (∀ x, x ∣ n → x < b → 2 * x < b) ↔ ∀ y, y ∣ n → a < y → 2 * a < y := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  constructor
  · rintro H y ⟨x, hx⟩ hay
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have e : b * a = y * x := h.trans hx
    have := cross x y a b 1 hx0 e.symm (by omega)
    exact cross a b x y 2 ha e (H x ⟨y, by rw [hx, Nat.mul_comm]⟩ (by omega))
  · rintro H x ⟨y, hy⟩ hxb
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have e : b * a = y * x := h.trans (hy.trans (Nat.mul_comm x y))
    have := cross a b x y 1 ha e (by omega)
    exact cross x y a b 2 hx0 e.symm (H y ⟨x, by rw [hy, Nat.mul_comm]⟩ (by omega))

/-- For such a divisor `b`, with `r = srsRowLen n`: `b > r` exactly when `2 (n / b) ≤ r`. -/
theorem big_iff (n r a b : ℕ) (hn : 1 ≤ n) (h1 : r * (r + 1) ≤ 2 * n)
    (h2 : 2 * n < (r + 1) * (r + 2)) (h : b * a = n) (hB : ∀ x, x ∣ n → x < b → 2 * x < b) :
    r < b ↔ 2 * a ≤ r := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have e : 2 * n = b * (2 * a) := by rw [← h, Nat.mul_left_comm]
  constructor
  · intro hb
    by_contra hc
    rcases Nat.lt_or_ge b (r + 2) with q | q
    · obtain rfl : b = r + 1 := by omega
      rw [e] at h2
      have := Nat.lt_of_mul_lt_mul_left h2
      have := hB a ⟨r + 1, by rw [← h, Nat.mul_comm]⟩ (by omega)
      omega
    · have := Nat.mul_le_mul q (show r + 1 ≤ 2 * a by omega)
      rw [Nat.mul_comm (r + 2)] at this
      omega
  · intro ha2
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) ha2
    rw [Nat.mul_succ] at h1
    obtain rfl : r = 0 := by omega
    omega

/-- Among `g 0, …, g n` with `g 0 ≤ 0`, as many runs of positive values start as end, plus one
if `g n > 0`. -/
theorem starts_ends (g : ℕ → ℤ) (h0 : ¬ 0 < g 0) (n : ℕ) :
    ((Icc 1 n).filter fun k => 0 < g k ∧ ¬ 0 < g (k - 1)).card =
      ((range n).filter fun k => 0 < g k ∧ ¬ 0 < g (k + 1)).card + if 0 < g n then 1 else 0 := by
  induction n with
  | zero =>
    rw [if_neg h0, Icc_eq_empty (by omega : ¬ 1 ≤ 0)]
    rfl
  | succ n ih =>
    have e : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [e, range_add_one, filter_insert, filter_insert]
    by_cases a : 0 < g (n + 1) <;> by_cases c : 0 < g n <;>
      simp only [not_lt, c, a, ↓reduceIte, add_zero, add_tsub_cancel_right, not_true_eq_false,
        not_false_eq_true, and_false, and_self, and_true, mem_filter, mem_Icc, mem_range,
        le_add_iff_nonneg_left, zero_le, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero,
        lt_self_iff_false, true_and, false_and, card_insert_of_notMem,
        Nat.add_right_cancel_iff] at ih ⊢ <;>
      exact ih

/-- The number of parts is the number of run starts at legs `≤ r` plus the number of run ends
at legs `< r`. -/
theorem parts_count (n : ℕ) (hn : 1 ≤ n) :
    srsNumParts n =
      ((Icc 1 (srsRowLen n)).filter fun k =>
        0 < srsLegWidth n k ∧ ¬ 0 < srsLegWidth n (k - 1)).card +
      ((range (srsRowLen n)).filter fun k =>
        0 < srsLegWidth n k ∧ ¬ 0 < srsLegWidth n (k + 1)).card := by
  have h0 : ¬ 0 < srsLegWidth n 0 := by
    rw [srsLegWidth, Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty]
    exact lt_irrefl 0
  obtain ⟨c, hc⟩ : ∃ c, srsRowLen n = c + 1 :=
    ⟨srsRowLen n - 1, by have := (le_rowLen n 1).2 (by omega); omega⟩
  obtain ⟨e, he⟩ : ∃ e, srsLegTail n (c + 1) - srsLegTail n (c + 1 + 1) = e + 1 :=
    ⟨srsLegTail n (c + 1) - srsLegTail n (c + 1 + 1) - 1,
      by have := leg_pos n (c + 1) (by omega) (by omega); omega⟩
  obtain ⟨l, hl⟩ : ∃ l, srsWidthsHalf n = l ++ [srsLegWidth n (c + 1)] := by
    unfold srsWidthsHalf
    rw [hc, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [he, List.replicate_succ', ← List.append_assoc]
    exact ⟨_, rfl⟩
  have p := cpr_pal l (srsLegWidth n (c + 1))
  rw [← hl, ← hc] at p
  have s : countPosRunsAux false (srsWidthsHalf n) = _ :=
    (cpr_stutter false (fun i => srsLegTail n (i + 1) - srsLegTail n (i + 1 + 1))
      (fun i => srsLegWidth n (i + 1)) (List.range (srsRowLen n)) fun i hi =>
        leg_pos n (i + 1) (by omega) (by have := List.mem_range.1 hi; omega)).trans
      (cpr_range (srsLegWidth n) h0 (srsRowLen n)).1
  have t := starts_ends (srsLegWidth n) h0 (srsRowLen n)
  rw [s] at p
  show countPosRunsAux false (srsWidthsHalf n ++ (srsWidthsHalf n).reverse.tail) = _
  split_ifs at p t <;> omega

/-- For a strictly increasing list, the gaps `2 a < b` between neighbours are counted by their
upper ends. -/
theorem gaps (a : ℕ) (t : List ℕ) (h : (a :: t).Pairwise (· < ·)) :
    countDenseGaps (a :: t) = (t.filter fun b => ∀ x ∈ a :: t, x < b → 2 * x < b).length := by
  induction t generalizing a with
  | nil => rfl
  | cons b r ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.1 h
    have hbr := (List.pairwise_cons.1 hb).1
    have e : r.filter (fun c => ∀ x ∈ a :: b :: r, x < c → 2 * x < c) =
        r.filter fun c => ∀ x ∈ b :: r, x < c → 2 * x < c :=
      List.filter_congr fun c hc => decide_eq_decide.2
        ⟨fun H x hx => H x (List.mem_cons_of_mem _ hx), fun H x hx hxc => by
          rcases List.mem_cons.1 hx with rfl | hx
          · have := H b List.mem_cons_self (hbr c hc)
            have := ha b List.mem_cons_self
            omega
          · exact H x hx hxc⟩
    have f : (∀ x ∈ a :: b :: r, x < b → 2 * x < b) ↔ 2 * a < b :=
      ⟨fun H => H a List.mem_cons_self (ha b List.mem_cons_self), fun H x hx hxb => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact H
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · have := hbr x hx; omega⟩
    rw [countDenseGaps, ih b hb, List.filter_cons, e]
    by_cases q : 2 * a < b
    · rw [if_pos q, if_pos (decide_eq_true (f.2 q)), List.length_cons]; omega
    · rw [if_neg q, if_neg (fun H => q (f.1 (of_decide_eq_true H))), Nat.zero_add]

/-- Hence `1 +` the number of gaps counts the entries above twice every smaller entry. -/
theorem dense_eq (l : List ℕ) (h : l.Pairwise (· < ·)) (hne : l ≠ []) :
    1 + countDenseGaps l = (l.filter fun b => ∀ x ∈ l, x < b → 2 * x < b).length := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have q : ∀ x ∈ a :: t, x < a → 2 * x < a := fun x hx hxa => by
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := (List.pairwise_cons.1 h).1 x hx; omega
  rw [gaps a t h, List.filter_cons, if_pos (decide_eq_true q), List.length_cons, Nat.add_comm]

/-- The number of 2-dense sublists as a count of divisors. -/
theorem dense_card (n : ℕ) (hn : 1 ≤ n) :
    numTwoDenseSublists n =
      ((range (n + 1)).filter fun b =>
        (1 ≤ b ∧ b ∣ n) ∧ ∀ x < b, x ∣ n → 2 * x < b).card := by
  have hm : ∀ x, x ∈ sortedDivisors n ↔ 1 ≤ x ∧ x ∣ n := fun x => by
    unfold sortedDivisors
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2), h⟩⟩
  have hp : (sortedDivisors n).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  unfold numTwoDenseSublists
  rw [if_neg (by omega), dense_eq _ hp (List.ne_nil_of_mem ((hm 1).2 ⟨le_rfl, one_dvd n⟩)),
    ← List.toFinset_card_of_nodup ((hp.filter _).imp ne_of_lt)]
  refine congrArg card (Finset.ext fun b => ?_)
  rw [List.mem_toFinset, List.mem_filter, hm, decide_eq_true_iff, mem_filter, mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.1.2), h.1, fun x hx hd =>
      h.2 x ((hm x).2 ⟨Nat.pos_of_dvd_of_pos hd hn, hd⟩) hx⟩,
    fun h => ⟨h.2.1, fun x hx hxb => h.2.2 x hxb ((hm x).1 hx).2⟩⟩

/-- The symmetric representation of sigma(n) has as many parts as `n` has 2-dense sublists of
divisors. -/
theorem parts_eq (n : ℕ) (hn : 1 ≤ n) : srsNumParts n = numTwoDenseSublists n := by
  have r1 := (le_rowLen n (srsRowLen n)).1 le_rfl
  have r2 : 2 * n < (srsRowLen n + 1) * (srsRowLen n + 2) := by
    by_contra hc
    have := (le_rowLen n (srsRowLen n + 1)).2 (not_lt.1 hc)
    omega
  have r0 : srsRowLen n ≤ 2 * n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans r1
  rw [parts_count n hn, dense_card n hn]
  refine Eq.trans ?_ (card_filter_add_card_filter_not fun b => b ≤ srsRowLen n)
  congr 1
  · refine congrArg card (Finset.ext fun k => ?_)
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨k1, k2⟩, hs⟩
      have := (start_iff n k k1 (by omega)).1 hs
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn this.1), ⟨k1, this.1⟩,
        fun x hx hd => this.2 x hd hx⟩, k2⟩
    · rintro ⟨⟨_, ⟨k1, kd⟩, H⟩, k2⟩
      exact ⟨⟨k1, k2⟩, (start_iff n k k1 (by omega)).2 ⟨kd, fun x hd hx => H x hx hd⟩⟩
  · symm
    refine card_bij (fun b _ => 2 * (n / b) - 1) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_range] at hb ⊢
      obtain ⟨⟨_, ⟨b1, bd⟩, H⟩, br⟩ := hb
      have e : b * (n / b) = n := Nat.mul_div_cancel' bd
      have H' : ∀ x, x ∣ n → x < b → 2 * x < b := fun x hd hx => H x hx hd
      have a1 : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd hn bd) b1
      have := (big_iff n _ (n / b) b hn r1 r2 e H').1 (by omega)
      exact ⟨by omega, (end_iff n _ (by omega)).2
        ⟨n / b, by omega, Nat.div_dvd_of_dvd bd, (mirror n _ b hn e).1 H'⟩⟩
    · intro b hb b' hb' hbb
      simp only [mem_filter, mem_range] at hb hb'
      obtain ⟨⟨_, ⟨b1, bd⟩, _⟩, _⟩ := hb
      obtain ⟨⟨_, ⟨b1', bd'⟩, _⟩, _⟩ := hb'
      have a1 : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd hn bd) b1
      have a1' : 1 ≤ n / b' := Nat.div_pos (Nat.le_of_dvd hn bd') b1'
      have e : b * (n / b) = n := Nat.mul_div_cancel' bd
      have e' : b' * (n / b') = n := Nat.mul_div_cancel' bd'
      have hbb : 2 * (n / b) - 1 = 2 * (n / b') - 1 := hbb
      have q : n / b = n / b' := by omega
      rw [← q] at e'
      exact Nat.eq_of_mul_eq_mul_right a1 (e.trans e'.symm)
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      obtain ⟨kr, hk⟩ := hk
      obtain ⟨a, e, ad, H⟩ := (end_iff n k (by omega)).1 hk
      have ea : n / a * a = n := Nat.div_mul_cancel ad
      have H' := (mirror n a (n / a) hn ea).2 H
      have b1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd hn ad) (by omega)
      have := (big_iff n _ a (n / a) hn r1 r2 ea H').2 (by omega)
      refine ⟨n / a, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        exact ⟨⟨Nat.lt_succ_of_le (Nat.div_le_self ..), ⟨b1, Nat.div_dvd_of_dvd ad⟩,
          fun x hx hd => H' x hd hx⟩, by omega⟩
      · show 2 * (n / (n / a)) - 1 = k
        rw [Nat.div_div_self ad (by omega)]
        omega

end OMAProofA244579

theorem OMA.solution : type_of% @OMA.S_oeis_a244579.main := by
  intro k hk
  rw [OMAProofA244579.parts_eq k hk]
