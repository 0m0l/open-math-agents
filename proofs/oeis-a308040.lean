import OMAStatements.S_oeis_a308040

open OMA.S_oeis_a308040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308040.main := by
  have P k : A308040 k ↔ ∃ p < k - 1, p.Prime ∧ (∀ q < k - 1, q.Prime → q ≤ p) ∧ (k - p).Prime := by
    unfold A308040 IsPrevPrime; grind
  have R k p : (∃ q, PrimePair k p q) ↔ p ≤ k ∧ p.Prime ∧ (k-p).Prime :=
    ⟨fun ⟨q,h,g,e⟩ => ⟨by omega,h,by simpa [← e]⟩, fun ⟨_,h,g⟩ => ⟨_,h,g,by omega⟩⟩
  refine ⟨fun _ k hk => ?_, ?_, by unfold IsPrevPrime; decide, rfl, by decide, by rw [P]; decide⟩
  · simp only [A308040, GoldbachPartitionUsing, R, IsPrevPrime]
    clear R
    grind
  · simp only [P, A014091, R]
    decide
