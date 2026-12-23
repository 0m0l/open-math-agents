import OMAReductions.R_oeis_a399907_R3

/-!
Positivity for the greedy quasi-barrycade of Dębski et al. (arXiv:2609.18476).
OEIS A399907, formalized by Sudharsan Rajendiran, reduction R3 by
@HilbertsProgram42 (#329921). Credit to @jh005479-sudo for the stronger
row_positive_injective theorem and the gap observation in R2 (#164370).
Here we propagate just the existence of arbitrarily long free intervals.
-/

open OMA.S_oeis_a399907 Finset Filter

private def Gaps (F : Set ℕ) : Prop :=
  ∀ b w : ℕ, ∃ s : ℕ, b ≤ s ∧ ∀ x : ℕ, s ≤ x → x ≤ s + w → x ∉ F

private lemma entry_eq (F : Set ℕ) (k : ℕ) :
    rowWith F k = sInf {m : ℕ | 0 < m ∧ m ∉ pre F k ∧ (pre F k).sum + m ∉ F} := by
  have len : (pre F k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pre, ih]
  rw [rowWith, pre, List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]
  rfl

private lemma entry_ok {F : Set ℕ} (hF : Gaps F) (k : ℕ) :
    0 < rowWith F k ∧ rowWith F k ∉ pre F k := by
  let l := pre F k
  obtain ⟨s, hs, free⟩ := hF (l.sum + l.sum + 1) 0
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum + m ∉ F}.Nonempty := by
    refine ⟨s - l.sum, by omega, fun h => ?_, ?_⟩
    · have := List.le_sum_of_mem h
      omega
    · rw [Nat.add_sub_of_le (show l.sum ≤ s by omega)]
      exact free s le_rfl le_rfl
  rw [entry_eq]
  exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩

private lemma no_repeat {F : Set ℕ} (hF : Gaps F) : Function.Injective (rowWith F) := by
  have before {i j : ℕ} (h : i < j) : rowWith F i ≠ rowWith F j := by
    have mem : rowWith F i ∈ pre F j := by
      induction j with
      | zero => omega
      | succ j ih =>
        rw [pre, List.mem_append]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
        · exact Or.inl (ih h')
        · exact Or.inr (List.mem_singleton.mpr (entry_eq F i))
    intro he
    exact (entry_ok hF j).2 (he ▸ mem)
  exact fun i j h => le_antisymm (le_of_not_gt fun t => before t h.symm)
    (le_of_not_gt fun t => before t h)

-- Far enough along the new row, its consecutive sums differ by more
-- than the length of two test intervals. At least one stays free.
private lemma add_row {F : Set ℕ} (hF : Gaps F) : Gaps (F ∪ psums (rowWith F)) := by
  intro b w
  let S := fun k : ℕ => ∑ i ∈ range (k + 1), rowWith F i
  have mono : Monotone S := by
    intro i j hij
    exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hij))
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((no_repeat hF).nat_tendsto_atTop.eventually (eventually_gt_atTop (2*w+1)))
  obtain ⟨s, hs, free⟩ := hF (b + S K + 1) (2*w + 1)
  by_cases hit : ∃ i, s ≤ S i ∧ S i ≤ s + w
  · obtain ⟨i, hi, hi'⟩ := hit
    have late : K < i := lt_of_not_ge fun h => by have := mono h; omega
    have big : 2*w + 1 < rowWith F (i+1) := hK _ (by omega)
    have step : S (i+1) = S i + rowWith F (i+1) := sum_range_succ _ _
    refine ⟨s+w+1, by omega, fun x hx hx' h => ?_⟩
    rcases h with h | ⟨j, hj⟩
    · exact free x (by omega) (by omega) h
    · change x = S j at hj
      rcases le_or_gt j i with h | h
      · have := mono h
        omega
      · have : S (i+1) ≤ S j := mono h
        omega
  · refine ⟨s, by omega, fun x hx hx' h => ?_⟩
    rcases h with h | ⟨j, hj⟩
    · exact free x hx (by omega) h
    · change x = S j at hj
      exact hit ⟨j, hj ▸ hx, hj ▸ hx'⟩

private lemma gaps_forb (n : ℕ) : Gaps (forb n) := by
  induction n with
  | zero => exact fun b _ => ⟨b, le_rfl, fun _ _ _ => by simp [forb]⟩
  | succ n ih => exact add_row ih

theorem OMA.solution : OMA.R_oeis_a399907_R3.H1 := by
  intro n k
  exact (entry_ok (gaps_forb (n - 1)) k).1
