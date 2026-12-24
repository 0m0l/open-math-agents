import OMAStatements.S_arxiv_2201_09452

open OMA.S_arxiv_2201_09452

-- Unfold everything with simp; for the forward direction, a strong induction on the column element x
-- shows that if j were a run start then x would be a run start beating j, contradicting fireworks.
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09452.main := by
  intro n w
  simp [Fireworks, RunStart, rotheColumn, IsGreatest, upperBounds, Set.Nonempty]
  refine ⟨fun h j x hx hwx => ?_, fun h i j hij _ hj => not_le.1 fun hji => let ⟨k, ⟨⟨_, hk⟩, _⟩, hkj⟩ := h j i hij (hji.lt_of_ne (by simp; omega)); lt_asymm (hj k hkj) hk⟩
  by_contra! hj
  induction x using WellFoundedLT.induction
  next ih => exact lt_asymm (h _ j hx (fun i hi => not_le.1 fun hc => ih i (by omega) (by omega) (hwx.trans_le hc)) fun i hi => not_le.1 fun hc => hj i ⟨⟨by omega, hc.lt_of_ne (by simp; omega)⟩, fun _ _ _ => by omega⟩ hi) hwx
