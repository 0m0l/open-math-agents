import OMAStatements.S_oeis_a088195

open OMA.S_oeis_a088195

private theorem cm {p a : ℕ} [Fact p.Prime]
    (ha : a < p) (sq : IsSquare (a : ZMod p))
    (above : ∀ b : ℕ, a < b → b < p → legendreSym p b = -1) :
    largestResidue p = a := by
  let : DecidablePred (fun b : ℕ => IsSquare (b : ZMod p)) := Classical.decPred _
  unfold largestResidue
  refine le_antisymm (Finset.sup_le fun b hb => ?_)
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, sq⟩))
  obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hb
  exact le_of_not_gt fun h =>
    (legendreSym.eq_neg_one_iff' p).mp (above b h (Finset.mem_range.mp hr)) hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088195.main) := by
  intro claim
  have sqQ : IsSquare (574001 : ZMod 574003) := ⟨370481, by decide⟩
  have sqP : IsSquare (574000 : ZMod 574031) := ⟨291852, by decide⟩
  have : Fact (Nat.Prime 574003) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 574031) := ⟨by norm_num⟩
  have maxima : largestResidue 574003 = 574001 ∧ largestResidue 574031 = 574000 := by
    refine ⟨cm (by decide) sqQ ?_, cm (by decide) sqP ?_⟩
    all_goals intro b lo hi; interval_cases b <;> norm_num
  have bad := claim 574003 574031 Fact.out Fact.out (by decide)
    (fun r lo hi => by interval_cases r <;> norm_num)
  rw [maxima.1, maxima.2] at bad
  norm_num at bad
