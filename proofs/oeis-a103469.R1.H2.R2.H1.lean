import OMAReductions.R_oeis_a103469_R1_H2_R2

-- Proof of OMA.R_oeis_a103469_R1_H2_R2.H1:
-- For every n > 3, #{v : Fin n | step (v+1) ≤ n} = n/2 + (((n-1)/3)+1)/2.

private lemma card_fin_eq_range (n : ℕ) :
    (Finset.univ.filter (fun v : Fin n => OMA.S_oeis_a103469.step (v.val + 1) ≤ n)).card =
      ((Finset.range n).filter (fun k => OMA.S_oeis_a103469.step (k + 1) ≤ n)).card := by
  refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
    exact ⟨v.isLt, hv⟩
  · intro v1 _ v2 _ h
    exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, hk.1⟩, by simpa using hk.2, rfl⟩

private lemma step_eq_succ_iff (n k : ℕ) (hk : k < n) :
    OMA.S_oeis_a103469.step (k + 1) = n + 1 ↔ (n % 6 = 3 ∧ k = n / 3 - 1) := by
  unfold OMA.S_oeis_a103469.step
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma step_succ_le_iff (n : ℕ) :
    OMA.S_oeis_a103469.step (n + 1) ≤ n + 1 ↔ n % 2 = 1 := by
  unfold OMA.S_oeis_a103469.step
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma card_range_succ (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => OMA.S_oeis_a103469.step (k + 1) ≤ n + 1)).card =
      ((Finset.range n).filter (fun k => OMA.S_oeis_a103469.step (k + 1) ≤ n)).card +
        (if n % 6 = 3 then 1 else 0) + (if n % 2 = 1 then 1 else 0) := by
  simp only [Finset.card_filter, Finset.sum_range_succ]
  have hsum :
      (∑ k ∈ Finset.range n, if OMA.S_oeis_a103469.step (k + 1) ≤ n + 1 then 1 else 0) =
        (∑ k ∈ Finset.range n, if OMA.S_oeis_a103469.step (k + 1) ≤ n then 1 else 0) +
          (∑ k ∈ Finset.range n, if OMA.S_oeis_a103469.step (k + 1) = n + 1 then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    split_ifs <;> omega
  have hhit :
      (∑ k ∈ Finset.range n, if OMA.S_oeis_a103469.step (k + 1) = n + 1 then 1 else 0) =
        if n % 6 = 3 then 1 else 0 := by
    by_cases hmod : n % 6 = 3
    · rw [if_pos hmod]
      have hcongr :
          (∑ k ∈ Finset.range n, if OMA.S_oeis_a103469.step (k + 1) = n + 1 then 1 else 0) =
            ∑ k ∈ Finset.range n, if k = n / 3 - 1 then 1 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.mem_range] at hk
        simp [step_eq_succ_iff n k hk, hmod]
      rw [hcongr, Finset.sum_ite_eq']
      have hmem : n / 3 - 1 ∈ Finset.range n := by
        rw [Finset.mem_range]
        omega
      rw [if_pos hmem]
    · rw [if_neg hmod]
      refine Finset.sum_eq_zero ?_
      intro k hk
      rw [Finset.mem_range] at hk
      simp [step_eq_succ_iff n k hk, hmod]
  have hlast :
      (if OMA.S_oeis_a103469.step (n + 1) ≤ n + 1 then 1 else 0) =
        if n % 2 = 1 then 1 else 0 := by
    simp [step_succ_le_iff n]
  rw [hsum, hhit, hlast]

private lemma card_range_formula (n : ℕ) :
    ((Finset.range n).filter (fun k => OMA.S_oeis_a103469.step (k + 1) ≤ n)).card =
      n / 2 + (((n - 1) / 3 + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [card_range_succ, ih]
    split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a103469_R1_H2_R2.H1 := by
  intro n _hn
  rw [card_fin_eq_range, card_range_formula]
