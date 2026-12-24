import OMAReductions.R_mse_4815847_R2_H1_R1

/-!
Near a column cut, whole columns are ordered before the entries on the
other side of the central boundary. For odd bottom rows the set of early
entries also includes the central column except for its last entry.
In either case its sum is below half and any later entry crosses half.
-/

open Finset
open OMA.S_mse_4815847
open OMA.R_mse_4815847_R2

namespace PascalPivot

private theorem ordered_subset_obstruction
    {N : ℕ} {a b c : ℝ} (avoid : ∀ p ∈ entries N, side a b c p ≠ 0)
    (below : Finset (ℕ × ℕ)) (hbelow : below ⊆ entries N)
    (horder : ∀ p ∈ below, ∀ q ∈ entries N, q ∉ below → side a b c p ≤ side a b c q)
    (low : 2 * ∑ p ∈ below, p.1.choose p.2 < ∑ p ∈ entries N, p.1.choose p.2)
    (high : ∀ q ∈ entries N, q ∉ below →
      (∑ p ∈ entries N, p.1.choose p.2) <
        2 * ((∑ p ∈ below, p.1.choose p.2) + q.1.choose q.2)) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  let f : ℕ × ℕ → ℕ := fun p => p.1.choose p.2
  let neg := (entries N).filter fun p => side a b c p < 0
  intro heq
  have hcompl : (entries N).filter (fun p => ¬side a b c p < 0) =
      (entries N).filter (fun p => 0 < side a b c p) := by
    refine filter_congr ?_
    intro p hpe
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (avoid p hpe).symm,
      fun h hn => (not_lt_of_ge h.le) hn⟩
  have ht := sum_filter_add_sum_filter_not (entries N) (fun p => side a b c p < 0) f
  rw [hcompl, heq] at ht
  change (∑ p ∈ neg, f p) + ∑ p ∈ neg, f p = ∑ p ∈ entries N, f p at ht
  change 2 * ∑ p ∈ below, f p < ∑ p ∈ entries N, f p at low
  by_cases hin : neg ⊆ below
  · have hle := sum_le_sum_of_subset_of_nonneg (f := f) hin (fun _ _ _ => Nat.zero_le _)
    omega
  · obtain ⟨q,hqNeg,hqOut⟩ := Finset.not_subset.mp hin
    have ⟨hqE, hqLT⟩ := mem_filter.mp hqNeg
    have hsub : insert q below ⊆ neg := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hqNeg
      · exact mem_filter.mpr ⟨hbelow hp,
          (horder p hp q hqE hqOut).trans_lt hqLT⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hqOut] at hle
    have hhigh := high q hqE hqOut
    change (∑ p ∈ entries N, f p) < 2 * ((∑ p ∈ below, f p) + f q) at hhigh
    omega

private theorem cols_before {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (∑ p ∈ (entries N).filter (fun p => p.2 < m), p.1.choose p.2) + m + (N+1) =
      ∑ j ∈ range (m+1), (N+1).choose j := by
  rw [cols_split N (fun k : ℕ => k < m)]
  have hset : (Ioo 0 N).filter (fun k : ℕ => k < m) = Ioc 0 (m-1) := by
    ext k
    simp only [mem_filter, mem_Ioo, mem_Ioc]
    omega
  rw [hset]
  have h := colsL N (m-1) (by omega)
  simpa only [show m-1+1 = m by omega, show m-1+2 = m+1 by omega, Nat.add_assoc] using h

private theorem col_without_last {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    (∑ p ∈ (entries N).filter (fun p => p.2 = m ∧ p.1 < N), p.1.choose p.2) + 1 =
      N.choose (m+1) := by
  rw [sum_filter, sum_entries_cols, sum_eq_single m]
  · simp only [true_and]
    rw [← sum_filter]
    have hset : (Ioc m N).filter (fun r : ℕ => r < N) = Ioc m (N-1) := by
      ext r
      simp only [mem_filter, mem_Ioc]
      omega
    rw [hset]
    have h := col_sum_add (N := N-1) (k := m) (by omega)
    simpa only [show N-1+1 = N by omega] using h
  · intro j _ hj
    simp [hj]
  · intro hm0
    exact False.elim (hm0 (mem_Ioo.mpr ⟨by omega,hmN⟩))

private theorem sum_before_union (N m : ℕ) :
    (∑ p ∈ (entries N).filter (fun p => p.2 < m ∨ (p.2 = m ∧ p.1 < N)),
      p.1.choose p.2) =
      (∑ p ∈ (entries N).filter (fun p => p.2 < m), p.1.choose p.2) +
      (∑ p ∈ (entries N).filter (fun p => p.2 = m ∧ p.1 < N), p.1.choose p.2) := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hlt : p.2 < m
  · have hne : p.2 ≠ m := ne_of_lt hlt
    simp [hlt,hne]
  · simp [hlt]

theorem even_pivot {m : ℕ} (hm : 1 ≤ m) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : a * ((m : ℝ)-1) ≤ b)
    (avoid : ∀ p ∈ entries (2*m), side a b c p ≠ 0) :
    ∑ p ∈ (entries (2*m)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m)).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  let below := (entries (2*m)).filter fun q => q.2 < m
  have hL := cols_before (N := 2*m) hm (by omega)
  change (∑ q ∈ below, q.1.choose q.2) + m + (2*m+1) =
    ∑ j ∈ range (m+1), (2*m+1).choose j at hL
  have hT := total_add (2*m)
  have hP := partial_reflect (n := 2*m+1) (m := m) (by omega)
  rw [show 2*m+1-m = m+1 by omega] at hP
  have hbT : (∑ q ∈ entries (2*m), q.1.choose q.2) =
      2 * (∑ q ∈ below, q.1.choose q.2) + 2*m := by omega
  refine ordered_subset_obstruction avoid below (filter_subset _ _) ?_ ?_ ?_
  · intro p hp q hq hqOut
    have ⟨hpE, hpK⟩ := mem_filter.mp hp
    have hqK : m ≤ q.2 := by
      exact le_of_not_gt (fun h => hqOut (mem_filter.mpr ⟨hq,h⟩))
    have hpR := (mem_entries.mp hpE).1
    have hqR := (mem_entries.mp hq).2.2
    have hx : (p.1 : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hpR
    have hy : (m : ℝ)+1 ≤ (q.1 : ℝ) := by exact_mod_cast (show m+1 ≤ q.1 by omega)
    have hu : (p.2 : ℝ)+1 ≤ m := by exact_mod_cast (show p.2+1 ≤ m by omega)
    have hv : (m : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqK
    unfold side
    nlinarith only [hr, mul_le_mul_of_nonneg_left hx ha.le,
      mul_le_mul_of_nonneg_left hy ha.le, mul_le_mul_of_nonneg_left hu hb.le,
      mul_le_mul_of_nonneg_left hv hb.le]
  · rw [hbT]
    omega
  · intro q hq hqOut
    have hqK : m ≤ q.2 := le_of_not_gt (fun h => hqOut (mem_filter.mpr ⟨hq,h⟩))
    have hqI := (mem_entries.mp hq).2
    have hweight := self_le_choose q.1 q.2 hqI.1 hqI.2
    rw [hbT]
    omega

theorem odd_pivot {m : ℕ} (hm : 1 ≤ m) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr1 : a * ((m : ℝ)-1) ≤ 2*b) (hr2 : a * ((m : ℝ)-2) ≤ b)
    (avoid : ∀ p ∈ entries (2*m+1), side a b c p ≠ 0) :
    ∑ p ∈ (entries (2*m+1)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m+1)).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  let below := (entries (2*m+1)).filter fun q => q.2 < m ∨ (q.2 = m ∧ q.1 < 2*m+1)
  have hL := cols_before (N := 2*m+1) hm (by omega)
  have hQ := col_without_last (N := 2*m+1) hm (by omega)
  have hU : (∑ q ∈ below, q.1.choose q.2) =
        (∑ q ∈ (entries (2*m+1)).filter (fun q => q.2 < m), q.1.choose q.2) +
        (∑ q ∈ (entries (2*m+1)).filter (fun q => q.2 = m ∧ q.1 < 2*m+1),
          q.1.choose q.2) := sum_before_union _ _
  have hT := total_add (2*m+1)
  have hP := partial_reflect (n := 2*m+1+1) (m := m) (by omega)
  rw [show 2*m+1+1-m = (m+1)+1 by omega, sum_range_succ (n := m+1)] at hP
  have hC : (2*m+1+1).choose (m+1) = 2*((2*m+1).choose (m+1)) := by
    rw [Nat.choose_succ_succ', ← Nat.choose_symm_half]
    omega
  have hbT : (∑ q ∈ entries (2*m+1), q.1.choose q.2) =
      2 * (∑ q ∈ below, q.1.choose q.2) + 2*(m+1) := by omega
  refine ordered_subset_obstruction avoid below (filter_subset _ _) ?_ ?_ ?_
  · intro p hp q hq hqOut
    have ⟨hpE, hpP⟩ := mem_filter.mp hp
    have hpR := (mem_entries.mp hpE).1
    have hqR := (mem_entries.mp hq).1
    have hqI := (mem_entries.mp hq).2.2
    have hqK : m ≤ q.2 := le_of_not_gt (fun h => hqOut (mem_filter.mpr ⟨hq,Or.inl h⟩))
    unfold side
    by_cases hqEq : q.2 = m
    · have hqLast : q.1 = 2*m+1 := by
        by_contra! h
        exact hqOut (mem_filter.mpr ⟨hq, Or.inr ⟨hqEq, by omega⟩⟩)
      rw [hqEq, hqLast]
      rcases hpP with hk | ⟨hk,hr⟩
      · linarith only [
          mul_le_mul_of_nonneg_left (show (p.1 : ℝ) ≤ ↑(2*m+1 : ℕ) by exact_mod_cast hpR) ha.le,
          mul_lt_mul_of_pos_left (show (p.2 : ℝ) < (m : ℝ) by exact_mod_cast hk) hb]
      · rw [hk]
        linarith only [
          mul_lt_mul_of_pos_left (show (p.1 : ℝ) < ↑(2*m+1 : ℕ) by exact_mod_cast hr) ha]
    · have hy : (m : ℝ)+2 ≤ (q.1 : ℝ) := by exact_mod_cast (show m+2 ≤ q.1 by omega)
      have hv : (m : ℝ)+1 ≤ (q.2 : ℝ) := by exact_mod_cast (show m+1 ≤ q.2 by omega)
      rcases hpP with hk | ⟨hk,hr⟩
      · have hx : (p.1 : ℝ) ≤ 2*(m : ℝ)+1 := by exact_mod_cast hpR
        have hu : (p.2 : ℝ)+1 ≤ m := by exact_mod_cast (show p.2+1 ≤ m by omega)
        nlinarith only [hr1, mul_le_mul_of_nonneg_left hx ha.le,
          mul_le_mul_of_nonneg_left hy ha.le, mul_le_mul_of_nonneg_left hu hb.le,
          mul_le_mul_of_nonneg_left hv hb.le]
      · rw [hk]
        have hx : (p.1 : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast (show p.1 ≤ 2*m by omega)
        nlinarith only [hr2, mul_le_mul_of_nonneg_left hx ha.le,
          mul_le_mul_of_nonneg_left hy ha.le, mul_le_mul_of_nonneg_left hv hb.le]
  · rw [hbT]
    omega
  · intro q hq hqOut
    have hqK : m ≤ q.2 := le_of_not_gt (fun h => hqOut (mem_filter.mpr ⟨hq,Or.inl h⟩))
    have ⟨hqR, hqC, hqI⟩ := mem_entries.mp hq
    have hqH : m+2 ≤ q.1 := by
      by_contra! h
      have hEq : q.2 = m := by omega
      exact hqOut (mem_filter.mpr ⟨hq,Or.inr ⟨hEq,by omega⟩⟩)
    have hweight := self_le_choose q.1 q.2 hqC hqI
    rw [hbT]
    omega

end PascalPivot

namespace OMA.R_mse_4815847_R2_H1_R1_H2_R1

/-- Even bottom row in the remaining region of directions. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m : ℕ) : ℝ) - 5) * b → b < a * ((m : ℝ) - 1) →
    (∀ p ∈ entries (2*m), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m)).filter (fun p => side a b c p < 0), p.1.choose p.2

/-- Odd bottom row in the remaining region of directions. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a b c : ℝ, 0 < a → 0 < b →
    2 * a < (((2*m+1 : ℕ) : ℝ) - 5) * b →
    (2*b < a * ((m : ℝ) - 1) ∨ b < a * ((m : ℝ) - 2)) →
    (∀ p ∈ entries (2*m+1), side a b c p ≠ 0) →
    ∑ p ∈ (entries (2*m+1)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries (2*m+1)).filter (fun p => side a b c p < 0), p.1.choose p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2_H1_R1.H2 := by
  intro even odd N hN a b c ha hb hshallow avoid
  obtain ⟨m, hm, rfl | rfl⟩ :
    ∃ m : ℕ, 1 ≤ m ∧ (N = 2*m ∨ N = 2*m+1) := ⟨N/2, by omega, by omega⟩
  · rcases le_or_gt (a * ((m : ℝ)-1)) b with h | h
    · exact PascalPivot.even_pivot hm ha hb h avoid
    · exact even m hm a b c ha hb hshallow h avoid
  · by_cases h : 2*b < a * ((m : ℝ)-1) ∨ b < a * ((m : ℝ)-2)
    · exact odd m hm a b c ha hb hshallow h avoid
    · exact PascalPivot.odd_pivot hm ha hb
        (le_of_not_gt (fun h₁ => h (Or.inl h₁)))
        (le_of_not_gt (fun h₂ => h (Or.inr h₂))) avoid

end OMA.R_mse_4815847_R2_H1_R1_H2_R1
