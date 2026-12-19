import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

/-!
Bridge: if for every `k ≥ 2` there are arbitrarily large `m` with `6 * 2 ^ i * m + 1` prime for
`i < k` and `6 * 2 ^ k * m + 1` composite, then for every `k ≥ 2` infinitely many primes start a
second-kind Cunningham chain of exact length `k`. Proof: by induction, the `i`-th second-kind term
from `6 * m + 1` is `6 * 2 ^ i * m + 1`; the starts `6 * m + 1` exceed any bound, so the set is
infinite.
-/

namespace CunninghamBridgeH1

theorem term_closed (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ n ih =>
    rw [CunninghamChain.secondKindTerm, ih]
    have h : 2 * (6 * 2 ^ n * m + 1) = 6 * 2 ^ (n + 1) * m + 1 + 1 := by ring
    omega

end CunninghamBridgeH1

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hBm, hpr, hnp⟩ := h k hk a
  refine ⟨6 * m + 1, ?_, by omega⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [CunninghamBridgeH1.term_closed]
    exact hpr i hi
  · rw [CunninghamBridgeH1.term_closed]
    exact hnp
