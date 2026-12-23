import OMAReductions.R_mo_348741_R2

-- MO 348741, reduction R2.H1: uniform bound for the diagonal strip.
-- Proof copied verbatim from the reduction file (diagonal_strip, with
-- helper jacobi_three_values).
-- Credit: @jeonbik

open Filter Topology
open OMA.S_mo_348741 (Good sumAB sumCD)

private lemma jacobi_three_values (x : ℤ) :
    jacobiSym x 3 = if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1 := by
  have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [jacobiSym.mod_left x 3]
  change jacobiSym (x % 3) 3 = _
  rcases hm with h | h | h <;> rw [h] <;> norm_num


theorem OMA.solution : OMA.R_mo_348741_R2.H1 := by
  classical
  intro N K
  let s := Finset.range (N + 1)
  let f (a b : ℕ) : ℝ :=
    if (b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2)) ∧ a - b ≤ K
      then (jacobiSym ((a : ℤ) - b) 3 : ℝ) else 0
  have hcast : ((sumAB N fun a b => if a - b ≤ K then
      jacobiSym ((a : ℤ) - b) 3 else 0) : ℝ) = ∑ a ∈ s, ∑ b ∈ s, f a b := by
    unfold sumAB
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2) <;>
      by_cases hk : a - b ≤ K <;>
        simp only [f, h, hk, true_and, false_and, and_true, and_false, if_true, if_false,
          ite_self]
  have hpoint (a b : ℕ) : |f a b| ≤
      if 0 < b ∧ b ≤ N.sqrt then (if a ∈ Finset.Ioc b (b + K) then 1 else 0) else 0 := by
    by_cases h : (b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2)) ∧ a - b ≤ K
    · obtain ⟨⟨hab, hb, hp⟩, hk⟩ := h
      have hsqrt : b ≤ N.sqrt := by
        apply Nat.le_sqrt.mpr
        have hp' := hp.2.2
        nlinarith
      have ha : a ∈ Finset.Ioc b (b + K) := Finset.mem_Ioc.mpr ⟨hab, by omega⟩
      have hb' : 0 < b ∧ b ≤ N.sqrt := ⟨hb, hsqrt⟩
      simp only [f, if_pos (And.intro (And.intro hab (And.intro hb hp)) hk), if_pos hb', if_pos ha]
      rw [jacobi_three_values]
      split_ifs <;> norm_num
    · rw [show f a b = 0 by exact if_neg h, abs_zero]
      split_ifs <;> norm_num
  have hcolumn (b : ℕ) : (∑ a ∈ s, |f a b|) ≤
      if b ∈ Finset.Ioc 0 N.sqrt then (K : ℝ) else 0 := by
    by_cases hb : 0 < b ∧ b ≤ N.sqrt
    · simp only [Finset.mem_Ioc, if_pos hb]
      calc
        _ ≤ ∑ a ∈ s, (if a ∈ Finset.Ioc b (b + K) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro a _
          simpa only [if_pos hb] using hpoint a b
        _ = ((s.filter fun a => a ∈ Finset.Ioc b (b + K)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        _ ≤ ((Finset.Ioc b (b + K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
        _ = (K : ℝ) := by simp
    · simp only [Finset.mem_Ioc, if_neg hb]
      apply Finset.sum_nonpos
      intro a _
      simpa only [if_neg hb] using hpoint a b
  rw [hcast, Finset.sum_comm]
  calc
    |∑ b ∈ s, ∑ a ∈ s, f a b| ≤ ∑ b ∈ s, |∑ a ∈ s, f a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ s, ∑ a ∈ s, |f a b| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ s, (if b ∈ Finset.Ioc 0 N.sqrt then (K : ℝ) else 0) :=
      Finset.sum_le_sum fun b _ => hcolumn b
    _ = ((s.filter fun b => b ∈ Finset.Ioc 0 N.sqrt).card : ℝ) * K := by
      rw [← Finset.sum_filter]; simp
    _ ≤ ((Finset.Ioc 0 N.sqrt).card : ℝ) * K := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg K)
      exact_mod_cast Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).2)
    _ ≤ (K : ℝ) * Real.sqrt N := by
      rw [Nat.card_Ioc, Nat.sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg K)
