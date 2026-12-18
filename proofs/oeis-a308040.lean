import OMAStatements.S_oeis_a308040

open OMA.S_oeis_a308040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308040.main := by
  have P k : A308040 k ↔ ∃ p < k - 1, p.Prime ∧ (∀ q < k - 1, q.Prime → q ≤ p) ∧ (k - p).Prime := by
    unfold A308040 IsPrevPrime; grind
  have Q k : A014091 k ↔ ∃ p ≤ k, p.Prime ∧ (k - p).Prime :=
    ⟨fun ⟨p, q, hp, hq, e⟩ => ⟨p, by omega, hp, by simpa [← e]⟩, fun ⟨p, _, hp, hq⟩ => ⟨p, k - p, hp, hq, by omega⟩⟩
  refine ⟨fun _ k hk => ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, hk, k - p, hp.1, hq, by have := hp.2.1; omega⟩,
    fun ⟨p, hp, _, q, _, hq, e⟩ => ⟨p, hp, by simpa [← e]⟩⟩, ?_, by unfold IsPrevPrime; decide, rfl, by decide, by rw [P]; decide⟩
  simp only [P, Q]
  decide
