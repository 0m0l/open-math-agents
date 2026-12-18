import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1

/-! A hit of the greedy residual orbit gives a representation with at least two terms.
The original formalization of this step is Salofe's proof in pull request 5474. -/

namespace OMA

def residualStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)

def weight (n : ℕ) : ℚ := (n : ℚ) / 2 ^ n

lemma double_residual (r level : ℕ) :
    ((2 * r : ℕ) : ℚ) / 2 ^ (level + 1) = (r : ℚ) / 2 ^ level := by
  push_cast
  rw [pow_succ]
  field_simp

/-- The chosen terms account for the difference between the initial value and the residual.
If all transitions so far skipped, the residual exceeds the current level after the first step. -/
lemma orbit_invariant (n : ℕ) (hn : 0 < n) (j : ℕ) :
    ∃ taken : Finset ℕ,
      (∀ k ∈ taken, n < k ∧ k < n + 1 + j) ∧
      weight n = (∑ k ∈ taken, weight k) +
        (((residualStep^[j] (n + 1, 2 * n)).2 : ℕ) : ℚ) / 2 ^ (n + 1 + j) ∧
      (j = 0 ∨ taken.Nonempty ∨ n + 1 + j < (residualStep^[j] (n + 1, 2 * n)).2) := by
  have level_eq (i : ℕ) : (residualStep^[i] (n + 1, 2 * n)).1 = n + 1 + i := by
    induction i with
    | zero => simp
    | succ i ih => simp [Function.iterate_succ_apply', residualStep, ih, Nat.add_assoc]
  induction j with
  | zero =>
    refine ⟨∅, by simp, ?_, Or.inl rfl⟩
    simpa [weight] using (double_residual n n).symm
  | succ j ih =>
    obtain ⟨taken, bounds, sum_eq, gap⟩ := ih
    have level := level_eq j
    rw [Function.iterate_succ_apply', ← Nat.add_assoc (n + 1) j 1]
    set state := residualStep^[j] (n + 1, 2 * n)
    simp only [residualStep, level]
    by_cases take : n + 1 + j + 1 < state.2
    · simp only [if_pos take]
      have fresh : n + 1 + j ∉ taken := fun mem => (bounds _ mem).2.ne rfl
      refine ⟨insert (n + 1 + j) taken, ?_, ?_, Or.inr (Or.inl (by simp))⟩
      · intro k mem
        rcases Finset.mem_insert.mp mem with rfl | mem
        · omega
        · have := bounds k mem
          omega
      · rw [Finset.sum_insert fresh, double_residual,
          Nat.cast_sub (show n + 1 + j ≤ state.2 by omega), sum_eq]
        unfold weight
        ring
    · simp only [if_neg take]
      refine ⟨taken, fun k mem => ⟨(bounds k mem).1, by have := (bounds k mem).2; omega⟩,
        by rwa [double_residual], Or.inr ?_⟩
      rcases gap with rfl | nonempty | greater
      · right
        change n + 2 < 2 * (2 * n)
        omega
      · exact Or.inl nonempty
      · exact Or.inr (by omega)

end OMA

theorem OMA.solution : OMA.R_Erdos261_erdos_261_parts_ii_R1.H2 := by
  intro n j positive steps hit
  change (OMA.residualStep^[j] (n + 1, 2 * n)).2 = n + 1 + j at hit
  obtain ⟨taken, bounds, sum_eq, gap⟩ := OMA.orbit_invariant n positive j
  rw [hit] at sum_eq gap
  have nonempty : taken.Nonempty := by simpa [steps.ne'] using gap
  have fresh : n + 1 + j ∉ taken := fun mem => (bounds _ mem).2.ne rfl
  let terms := insert (n + 1 + j) taken
  have count : 2 ≤ terms.card := by
    rw [Finset.card_insert_of_notMem fresh]
    have := nonempty.card_pos
    omega
  have value : OMA.weight n = ∑ k ∈ terms, OMA.weight k := by
    rw [Finset.sum_insert fresh, sum_eq]
    unfold OMA.weight
    ring
  refine ⟨terms.card, count, fun i => (terms.equivFin.symm i).val,
    Subtype.val_injective.comp terms.equivFin.symm.injective, ?_, ?_⟩
  · intro i
    have mem := (terms.equivFin.symm i).property
    rcases Finset.mem_insert.mp mem with eq | mem
    · change 1 ≤ (terms.equivFin.symm i).val
      omega
    · exact positive.trans_le (bounds _ mem).1.le
  · change OMA.weight n = ∑ i, OMA.weight (terms.equivFin.symm i).val
    rw [value, ← Finset.sum_coe_sort terms]
    exact (Equiv.sum_comp terms.equivFin.symm (fun k : terms => OMA.weight k.val)).symm
