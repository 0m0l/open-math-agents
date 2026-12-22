import OMAReductions.R_oeis_a134143_R1
import Mathlib

open Nat

/-- Bits of the numbers below `d * 2 ^ k` that `d` does not divide. -/
def T (d : ℕ) : ℕ → ℕ
  | 0 => (2 ^ (d - 1) - 1) <<< 1
  | k + 1 => T d k ||| T d k <<< (d * 2 ^ k)

/-- Bits of the numbers in `[2, 2 ^ 18)` with no proper divisor in `[2, n + 2)`. -/
def P : ℕ → ℕ
  | 0 => (2 ^ (2 ^ 18 - 2) - 1) <<< 2
  | n + 1 => P n &&& (T (n + 2) (18 - log2 (n + 2)) ||| 2 ^ (n + 2))

/-- Bits of the smaller members of the twin prime pairs below `2 ^ 18`. -/
def X := P 510 &&& P 510 >>> 2

/-- Clear the lowest set bit `k` times. -/
def f : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => x != 0 && f k (x &&& (x - 1))

theorem t {d} (h : 0 < d) (k j) : (T d k).testBit j ↔ j < d * 2 ^ k ∧ j % d ≠ 0 := by
  induction k generalizing j with
  | zero =>
    simp [T, testBit_shiftLeft, testBit_two_pow_sub_one]
    constructor
    · intro h
      rw [mod_eq_of_lt] <;> omega
    · intro ⟨h, g⟩
      rw [mod_eq_of_lt h] at g
      omega
  | succ k ih =>
    have : d * 2 ^ k ≤ j → (j - d * 2 ^ k) % d = j % d := sub_mul_mod
    simp [T, testBit_shiftLeft, ih, pow_succ, ← mul_assoc]
    grind

theorem p (n j) : (P n).testBit j ↔ 2 ≤ j ∧ j < 2 ^ 18 ∧ ∀ d < n, j % (d + 2) ≠ 0 ∨ j = d + 2 := by
  induction n with
  | zero =>
    simp [P, testBit_shiftLeft, testBit_two_pow_sub_one]
    omega
  | succ n ih =>
    have : j < 2 ^ 18 → j < (n + 2) * 2 ^ (18 - log2 (n + 2)) := fun h => h.trans_le (by
      calc
        _ ≤ 2 ^ (log2 (n + 2) + (18 - log2 (n + 2))) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ _ := by
          rw [pow_add]
          gcongr
          exact log2_self_le (by omega))
    simp only [P, testBit_and, testBit_or, testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true, ih, t (succ_pos _), decide_eq_true_eq, forall_lt_succ_right]
    grind

theorem q {j} (h : j < 2 ^ 18) : (P 510).testBit j ↔ j.Prime := by
  rw [p]
  constructor
  · intro ⟨h2, _, g⟩
    by_contra k
    have := minFac_sq_le_self (by omega) k
    have := (minFac_prime (by omega : j ≠ 1)).two_le
    have := g (j.minFac - 2) (by nlinarith [Nat.sub_add_cancel this])
    rw [Nat.sub_add_cancel ‹_›] at this
    rcases this with h | h
    · exact h (mod_eq_zero_of_dvd (minFac_dvd j))
    · nlinarith
  · intro g
    refine ⟨g.two_le, h, fun d _ => or_iff_not_imp_left.2 fun h => ?_⟩
    have := (dvd_prime g).1 (dvd_of_mod_eq_zero (not_not.1 h))
    omega

abbrev W (p : ℕ) := p.Prime ∧ (p + 2).Prime

theorem x {j} (h : j + 2 < 2 ^ 18) : X.testBit j ↔ W j := by
  rw [X, testBit_and, testBit_shiftRight, Bool.and_eq_true, q (by omega), add_comm 2, q h]

theorem x' {j} (h : X.testBit j) : j + 2 < 2 ^ 18 := by
  rw [X, testBit_and, testBit_shiftRight, Bool.and_eq_true, p, p] at h
  omega

theorem F (k x) (h : f k x) : ∃ S : Finset ℕ, S.card = k ∧ ∀ i ∈ S, x.testBit i := by
  induction k generalizing x with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    simp [f] at h
    obtain ⟨S, hS, H⟩ := ih _ h.2
    have ⟨i, hi, g⟩ : ∃ i, x.testBit i ∧ i ∉ S := by
      by_contra! g
      have : x &&& (x - 1) = x := eq_of_testBit_eq fun i => by
        have := g i
        have := H i
        simp at *
        grind
      have := @and_le_right x (x - 1)
      omega
    exact ⟨insert i S, by simp [g, hS], by simp at *; grind⟩

theorem Y (l : List ℕ) (t) (h : (l.foldr (fun a s => X <<< (a + 1) ||| s) 40).testBit t) : t = 3 ∨ t = 5 ∨ ∃ a ∈ l, a + 1 ≤ t ∧ X.testBit (t - (a + 1)) := by
  induction l with
  | nil =>
    have : t < 6 := by
      by_contra! g
      rw [List.foldr_nil, testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos g))] at h
      contradiction
    revert h
    interval_cases t <;> decide
  | cons a l ih =>
    simp [testBit_shiftLeft] at *
    grind

theorem OMA.solution : OMA.R_oeis_a134143_R1.H1 := by
  intro n h1 h2
  have ⟨S, hS, H⟩ := F 2000 X (by decide +kernel)
  have c : 2000 ≤ count W (2 ^ 18 - 2) := by
    rw [count_eq_card_filter_range, ← hS]
    refine Finset.card_le_card fun i hi => ?_
    have := x' (H i hi)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (x this).1 (H i hi)⟩
  have l : ∀ hf : (Set.ofPred W).Finite, n - 1 < hf.toFinset.card := fun hf => lt_of_lt_of_le (by omega) (c.trans (count_le_card hf _))
  have w := nth_mem _ l
  have cn := count_nth l
  have lt := nth_lt_of_lt_count (p := W) (n := 2 ^ 18 - 2) (k := n - 1) (by omega)
  generalize ht : nth W (n - 1) = t at *
  have key a b (h : a ≤ b) (ha : W a) (hb : W b) (e : a + b + 1 = t) : 0 < OMA.S_oeis_a134143.countRepresentations n := by
    have := count_monotone W h
    have := count_strict_mono hb (by omega : b < t)
    refine Finset.card_pos.2 ⟨(count W a + 1, count W b + 1), Finset.mem_filter.2 ⟨by simp; omega, by omega, ?_⟩⟩
    change nth W (count W a) + (nth W (count W a) + 2) + (nth W (count W b) + (nth W (count W b) + 2)) = nth W (n - 1) + (nth W (n - 1) + 2)
    rw [nth_count ha, nth_count hb, ht]
    omega
  have h := (x (by omega)).2 w
  rw [← (by decide +kernel : X &&& ((List.range 4002).filter X.testBit).foldr (fun a s => X <<< (a + 1) ||| s) 40 = X), testBit_and, Bool.and_eq_true] at h
  rcases Y _ _ h.2 with rfl | rfl | ⟨a, ha, l, hb⟩
  · norm_num [W, count_succ] at cn
    omega
  · norm_num [W, count_succ] at cn
    omega
  · have ha := (List.mem_filter.1 ha).2
    have ha := (x (x' ha)).1 ha
    have hb := (x (x' hb)).1 hb
    exact (le_total a (t - (a + 1))).elim (key _ _ · ha hb (by omega)) (key _ _ · hb ha (by omega))
