import OMAReductions.R_oeis_a245159_R1

-- Step oeis-a245159.R1.H1: hypothesis H1 of reduction oeis-a245159.R1 = conjunct 1 of the root statement OMA.S_oeis_a245159.main.
-- The body below is adapted from the ACCEPTED root proof proofs/oeis-a245159.lean (only the generating-function
-- conjunct is proved here, and its transfer table is stored per state class); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.A245159Counting

open OMA.S_oeis_a245159
open Finset

private abbrev Marks := Fin 4 → Bool
private abbrev State := Fin 6 × Marks

private def start : State := (0, fun _ => false)

private def advance (s : State) (b : Fin 5) : State :=
  (⟨max s.1.val (b.val + 1), by have := s.1.isLt; have := b.isLt; omega⟩,
    fun v => decide (v.val < b.val ∨ (s.2 v = true ∧ b.val ≠ v.val)))

private def occurs {n : ℕ} (v : Fin 4) (w : Fin n → Fin 5) : Prop :=
  ∃ i : Fin n, (w i).val = v.val

private def leftOK {n : ℕ} (seen : ℕ) (w : Fin n → Fin 5) : Prop :=
  ∀ i : Fin n, ∀ v : Fin 4, v.val < (w i).val →
    v.val < seen ∨ ∃ j : Fin n, j < i ∧ (w j).val = v.val

private def rightOK {n : ℕ} (w : Fin n → Fin 5) : Prop :=
  ∀ i : Fin n, ∀ v : Fin 4, v.val < (w i).val →
    ∃ j : Fin n, i < j ∧ (w j).val = v.val

private def needed {n : ℕ} (marks : Marks) (w : Fin n → Fin 5) : Prop :=
  ∀ v : Fin 4, marks v = true → occurs v w

private def good {n : ℕ} (s : State) (w : Fin n → Fin 5) : Prop :=
  leftOK s.1.val w ∧ rightOK w ∧ needed s.2 w

private instance {n : ℕ} (s : State) (w : Fin n → Fin 5) : Decidable (good s w) := by
  unfold good leftOK rightOK needed occurs
  infer_instance

private lemma occurs_cons {n : ℕ} (b : Fin 5) (w : Fin n → Fin 5) (v : Fin 4) :
    occurs v (Fin.cons b w) ↔ b.val = v.val ∨ occurs v w := by
  simp only [occurs, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

private lemma earlier_cons {n : ℕ} (b : Fin 5) (w : Fin n → Fin 5) (i : Fin n) (v : Fin 4) :
    (∃ j : Fin (n + 1), j < i.succ ∧ (Fin.cons (α := fun _ => Fin 5) b w j).val = v.val) ↔
      b.val = v.val ∨ ∃ j : Fin n, j < i ∧ (w j).val = v.val := by
  simp [Fin.exists_fin_succ]

private lemma left_cons {n : ℕ} (seen : ℕ) (b : Fin 5) (w : Fin n → Fin 5) :
    leftOK seen (Fin.cons b w) ↔ b.val ≤ seen ∧ leftOK (max seen (b.val + 1)) w := by
  have allowed : (∀ v : Fin 4, v.val < b.val → v.val < seen) ↔ b.val ≤ seen := by
    constructor
    · intro h
      by_contra! hb
      let v : Fin 4 := ⟨seen, by have := b.isLt; omega⟩
      exact (Nat.lt_irrefl seen) (h v hb)
    · intro h v hv
      exact lt_of_lt_of_le hv h
  unfold leftOK
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.not_lt_zero, false_and, exists_false,
    or_false, earlier_cons, allowed]
  refine and_congr_right fun hb => ?_
  have seen_iff (v : Fin 4) : v.val < max seen (b.val + 1) ↔ v.val < seen ∨ b.val = v.val := by
    omega
  simp only [seen_iff, or_assoc]

private lemma right_cons {n : ℕ} (b : Fin 5) (w : Fin n → Fin 5) :
    rightOK (Fin.cons b w) ↔ rightOK w ∧ (∀ v : Fin 4, v.val < b.val → occurs v w) := by
  unfold rightOK occurs
  rw [Fin.forall_fin_succ, and_comm]
  simp [Fin.exists_fin_succ]

private lemma good_cons {n : ℕ} (s : State) (b : Fin 5) (w : Fin n → Fin 5) :
    good s (Fin.cons b w) ↔ b.val ≤ s.1.val ∧ good (advance s b) w := by
  unfold good
  rw [left_cons, right_cons]
  constructor
  · rintro ⟨⟨hb, hl⟩, ⟨hr, hhead⟩, hmarks⟩
    refine ⟨hb, hl, hr, ?_⟩
    intro v hv
    change decide (v.val < b.val ∨ (s.2 v = true ∧ b.val ≠ v.val)) = true at hv
    rcases of_decide_eq_true hv with h | ⟨hv, hbv⟩
    · exact hhead v h
    · exact ((occurs_cons b w v).mp (hmarks v hv)).resolve_left hbv
  · rintro ⟨hb, hl, hr, hmarks⟩
    refine ⟨⟨hb, hl⟩, ⟨hr, ?_⟩, ?_⟩
    · intro v hv
      exact hmarks v (by simp [advance, hv])
    · intro v hv
      rw [occurs_cons]
      by_cases he : b.val = v.val
      · exact Or.inl he
      · exact Or.inr (hmarks v (by simp [advance, hv, he]))

private lemma good_start {n : ℕ} (w : Fin n → Fin 5) :
    good start w ↔ InOrderBothEnds w := by
  constructor
  · rintro ⟨hl, hr, _⟩ i v hv
    let u : Fin 4 := ⟨v.val, by have := (w i).isLt; change v.val < (w i).val at hv; omega⟩
    have hleft := (hl i u hv).resolve_left (Nat.not_lt_zero _)
    obtain ⟨j, hj, hval⟩ := hleft
    obtain ⟨k, hk, hkval⟩ := hr i u hv
    exact ⟨⟨j, hj, Fin.ext hval⟩, ⟨k, hk, Fin.ext hkval⟩⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i v hv
      let u : Fin 5 := ⟨v.val, by have := v.isLt; omega⟩
      obtain ⟨j, hj, he⟩ := (h i u hv).1
      exact Or.inr ⟨j, hj, congrArg Fin.val he⟩
    · intro i v hv
      let u : Fin 5 := ⟨v.val, by have := v.isLt; omega⟩
      obtain ⟨j, hj, he⟩ := (h i u hv).2
      exact ⟨j, hj, congrArg Fin.val he⟩
    · simp [needed, start]

private def G (n : ℕ) (s : State) : ℤ :=
  ∑ w : Fin n → Fin 5, if good s w then 1 else 0

private def T (f : State → ℤ) (s : State) : ℤ :=
  ∑ b : Fin 5, if b.val ≤ s.1.val then f (advance s b) else 0

private lemma G_succ (n : ℕ) (s : State) : G (n + 1) s = T (G n) s := by
  unfold G T
  rw [← (Fin.consEquiv fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => by
    by_cases h : b.val ≤ s.1.val <;> simp [h, good_cons, Fin.consEquiv]

private lemma G_start (n : ℕ) : G n start = (a n : ℤ) := by
  unfold G a
  rw [← Finset.sum_filter]
  simp only [good_start, Finset.sum_const, nsmul_eq_mul, Int.mul_one]

/-- Counts after zero through nine steps; a count depends only on `min seen 4` and on the highest
pending obligation bit, so each step stores 25 classes. -/
private def row (k : ℕ) (s : State) : ℤ :=
  [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0,
   1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0,
   1, 1, 0, 0, 0, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0,
   2, 2, 1, 0, 0, 4, 4, 3, 0, 0, 5, 5, 4, 1, 0, 5, 5, 4, 1, 0, 5, 5, 4, 1, 0,
   4, 4, 3, 0, 0, 9, 9, 8, 1, 0, 14, 14, 13, 6, 0, 15, 15, 14, 7, 1, 15, 15, 14, 7, 1,
   9, 9, 8, 1, 0, 23, 23, 22, 7, 0, 42, 42, 41, 26, 1, 51, 51, 50, 35, 10, 52, 52, 51, 36, 11,
   23, 23, 22, 7, 0, 65, 65, 64, 33, 1, 134, 134, 133, 102, 12, 188, 188, 187, 156, 66, 202, 202, 201, 170, 80,
   65, 65, 64, 33, 1, 199, 199, 198, 135, 13, 455, 455, 454, 391, 90, 733, 733, 732, 669, 368, 855, 855, 854, 791, 490,
   199, 199, 198, 135, 13, 654, 654, 653, 526, 103, 1642, 1642, 1641, 1514, 548, 2989, 2989, 2988, 2861, 1895, 3845, 3845, 3844, 3717, 2751,
   654, 654, 653, 526, 103, 2296, 2296, 2295, 2040, 651, 6272, 6272, 6271, 6016, 2991, 12683, 12683, 12682, 12427, 9402, 18002, 18002, 18001, 17746, 14721].getD
    (25 * k + 5 * min s.1.1 4 +
      if s.2 3 then 4 else if s.2 2 then 3 else if s.2 1 then 2 else if s.2 0 then 1 else 0) 0

private lemma G_zero : ∀ s, G 0 s = row 0 s := by
  decide +kernel

private lemma row_step : ∀ k < 9, ∀ s : State, row (k + 1) s = T (row k) s := by
  decide +kernel

private lemma row_eq : ∀ n < 10, G n = row n
  | 0, _ => funext G_zero
  | n + 1, h => funext fun s => by rw [G_succ, row_eq n (by omega), row_step n (by omega)]

private def resid (n : ℕ) (s : State) : ℤ :=
  G (n+9) s - 17 * G (n+8) s + 118 * G (n+7) s - 434 * G (n+6) s +
    913 * G (n+5) s - 1097 * G (n+4) s + 696 * G (n+3) s - 180 * G (n+2) s

private lemma residual_step (n : ℕ) (s : State) : resid (n+1) s = T (resid n) s := by
  unfold resid
  simp only [Nat.add_right_comm n 1]
  rw [G_succ (n+9), G_succ (n+8), G_succ (n+7), G_succ (n+6), G_succ (n+5),
    G_succ (n+4), G_succ (n+3), G_succ (n+2)]
  simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring

private lemma residual_zero : ∀ n s, resid n s = 0
  | 0, s => by
    simp [resid, row_eq]
    revert s
    decide +kernel
  | n + 1, s => by simp [residual_step, T, residual_zero n]

theorem count_initial :
    a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 4 ∧ a 5 = 9 ∧ a 6 = 23 ∧ a 7 = 65 ∧ a 8 = 199 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> zify <;> rw [← G_start, row_eq] <;> decide

end OMA.A245159Counting

open OMA.S_oeis_a245159 OMA.A245159Counting OMA.R_oeis_a245159_R1 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a245159_R1.H1 :=
  by
  rw [H1, show ∀ F : PowerSeries ℚ,
      F * ((1 - X) ^ 2 * (1 - 2 * X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 5 * X)) =
        F - C 17 * (X ^ 1 * F) + C 118 * (X ^ 2 * F) - C 434 * (X ^ 3 * F) +
          C 913 * (X ^ 4 * F) - C 1097 * (X ^ 5 * F) + C 696 * (X ^ 6 * F) - C 180 * (X ^ 7 * F) by
      intro F
      simp only [map_ofNat]
      ring,
    show (X * (1 - 16 * X + 103 * X ^ 2 - 346 * X ^ 3 + 656 * X ^ 4 - 710 * X ^ 5 + 425 * X ^ 6 -
      124 * X ^ 7) : PowerSeries ℚ) = X ^ 1 - C 16 * X ^ 2 + C 103 * X ^ 3 - C 346 * X ^ 4 +
        C 656 * X ^ 5 - C 710 * X ^ 6 + C 425 * X ^ 7 - C 124 * X ^ 8 by
      simp only [map_ofNat]
      ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [count_initial]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have h := congrArg (Int.cast : ℤ → ℚ) (residual_zero m start)
    simp only [resid, G_start] at h
    push_cast at h
    simp (disch := omega) [Nat.add_sub_assoc]
    linear_combination h
