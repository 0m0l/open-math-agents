import OMAReductions.R_oeis_a025142_R1
import Mathlib

/-!
# A025142: cancellation under two run expansions

Credit: @Zihanbubu. Source: https://oeis.org/A025142, conjecture of
Jean-Christophe Hervé. In Z, mark successive occurrences of 1 with
alternating signs, starting positive. Sum the marks on odd and even
positions separately. Cons swaps positions and a new 1 negates old
marks. The total of the two coordinates is always zero or one.
-/

namespace OMA.R_oeis_a025142_R1_H2_R1
open OMA.S_oeis_a025142 Filter Topology Finset

/-- The exact discrepancy for a word after two expansions. -/
def H1 : Prop :=
  let Z (xs : List ℕ) := xs.foldr (fun x (r : ℝ × ℝ) =>
    if x = 1 then (1 - r.2, -r.1) else (r.2, r.1)) (0, 0)
  let D (xs : List ℕ) := (xs.map (fun x => if x = 2 then (1:ℝ) else -1)).sum
  ∀ xs : List ℕ, (∀ x ∈ xs, x = 1 ∨ x = 2) →
    ((Z xs).1 + (Z xs).2 = 0 ∨ (Z xs).1 + (Z xs).2 = 1) ∧
    D (expand 1 (expand 2 xs)) = -2 * (Z xs).1 - (Z xs).2

/-- Stop after the last complete input block. -/
def H2 : Prop :=
  let P (n : ℕ) := (List.range n).map (fun i => a (i+1))
  ∀ n, ∃ m : ℕ, m ≤ n ∧ n ≤ 4*m+4 ∧ (∀ x ∈ P m, x = 1 ∨ x = 2) ∧
    ∃ tail : List ℕ, tail.length ≤ 4 ∧ P n = expand 1 (expand 2 (P m)) ++ tail

/-- Sublinear signed count on odd positions only. -/
def H3 : Prop :=
  let P (n : ℕ) := (List.range n).map (fun i => a (i+1))
  let Z (xs : List ℕ) := xs.foldr (fun x (r : ℝ × ℝ) =>
    if x = 1 then (1 - r.2, -r.1) else (r.2, r.1)) (0, 0)
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m ≥ K, |(Z (P m)).1| < ε * m

theorem cancellation : H1 := by
  let Z (xs : List ℕ) := xs.foldr (fun x (r : ℝ × ℝ) =>
    if x = 1 then (1 - r.2, -r.1) else (r.2, r.1)) (0, 0)
  let D (xs : List ℕ) := (xs.map (fun x => if x = 2 then (1:ℝ) else -1)).sum
  have all (xs : List ℕ) (h : ∀ x ∈ xs, x = 1 ∨ x = 2) :
      ((Z xs).1 + (Z xs).2 = 0 ∨ (Z xs).1 + (Z xs).2 = 1) ∧
      D (expand 1 (expand 2 xs)) = -2 * (Z xs).1 - (Z xs).2 ∧
      D (expand 2 (expand 2 xs)) = 2 * (Z xs).1 + (Z xs).2 ∧
      D (expand 1 (expand 1 xs)) = -(Z xs).1 - 2 * (Z xs).2 ∧
      D (expand 2 (expand 1 xs)) = (Z xs).1 + 2 * (Z xs).2 := by
    induction xs with
    | nil => simp [Z, D, expand]
    | cons x xs ih =>
      obtain ⟨e, h1, h2, h3, h4⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases h x List.mem_cons_self with rfl | rfl <;>
        norm_num [Z, D, expand, List.replicate_succ] at e h1 h2 h3 h4 ⊢ <;>
        rcases e with e | e <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        first | left; linarith | right; linarith | linarith
  intro xs h
  exact ⟨(all xs h).1, (all xs h).2.1⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a025142_R1.H2 := by
  intro cancel blocks sparse
  let P (n : ℕ) := (List.range n).map (fun i => a (i+1))
  let Z (xs : List ℕ) := xs.foldr (fun x (r : ℝ × ℝ) =>
    if x = 1 then (1 - r.2, -r.1) else (r.2, r.1)) (0, 0)
  let D (xs : List ℕ) := (xs.map (fun x => if x = 2 then (1:ℝ) else -1)).sum
  have tailBound (l : List ℕ) : |D l| ≤ l.length := by
    induction l with
    | nil => simp [D]
    | cons x l ih =>
      change |(if x = 2 then (1:ℝ) else -1) + D l| ≤ _
      refine le_trans (abs_add_le _ _) ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      split <;> simp only [abs_neg, abs_one] <;> linarith
  have count (n : ℕ) :
      D (P n) = 2 * (((Icc 1 n).filter (fun i => a i = 2)).card : ℝ) - n := by
    have eq : D (P n) = ∑ i ∈ Icc 1 n, if a i = 2 then (1:ℝ) else -1 := by
      induction n with
      | zero => simp [P, D]
      | succ n ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih]
        simp [P, D, List.range_succ]
    rw [eq]
    calc
      _ = ∑ i ∈ Icc 1 n, (2 * (if a i = 2 then (1:ℝ) else 0) - 1) := by
        refine sum_congr rfl fun i _ => ?_
        split <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
        simp [Nat.card_Icc]
  unfold OMA.R_oeis_a025142_R1.H2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := sparse ε hε
  filter_upwards [eventually_ge_atTop (4*K+5),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (5/ε))]
      with n hn far
  obtain ⟨m, mn, nm, binary, t, ht, cut⟩ := blocks n
  have eq : P n = expand 1 (expand 2 (P m)) ++ t := cut
  have b : ∀ x ∈ P m, x = 1 ∨ x = 2 := binary
  obtain ⟨h, v⟩ := cancel (P m) b
  change (Z (P m)).1 + (Z (P m)).2 = 0 ∨ (Z (P m)).1 + (Z (P m)).2 = 1 at h
  change D (expand 1 (expand 2 (P m))) = -2 * (Z (P m)).1 - (Z (P m)).2 at v
  have add : D (P n) = D (expand 1 (expand 2 (P m))) + D t := by
    rw [eq]
    simp [D]
  have z : |(Z (P m)).1| < ε * m := hK m (by omega)
  have ts : |D t| ≤ 4 := le_trans (tailBound t) (by exact_mod_cast ht)
  have small : |D (P n)| < 2 * ε * n := by
    have mn' : (m:ℝ) ≤ n := by exact_mod_cast mn
    have e := mul_le_mul_of_nonneg_left mn' hε.le
    have f := (div_lt_iff₀ hε).mp far
    rw [abs_lt] at z ⊢
    rw [abs_le] at ts
    rcases h with h | h <;> constructor <;> linarith
  rw [count] at small
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [abs_lt] at small
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ n0]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ n0]
    linarith

end OMA.R_oeis_a025142_R1_H2_R1
