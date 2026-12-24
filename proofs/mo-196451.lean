import OMAStatements.S_mo_196451
import Mathlib
/-- Induction along the blowups shows every element of H i is z i (i ≤ n), so G is a point by injectivity of j; then c t = restrict of any lift of t is a well-defined bijection. -/
theorem OMA.solution : type_of% @OMA.S_mo_196451.main := by
  intro n H E z zero pull edge h0 hE hpull hedge A k V G modπ restrict delta j zeroG hj hdelta hres hsurj
  have hH : ∀ i, i ≤ n → ∀ v : H i, v = z i := by
    intro i
    induction i with
    | zero => intro _ v; exact h0 v
    | succ i ih =>
      intro hi v
      obtain ⟨u, hu⟩ := hedge i (by omega) v (hE i (by omega) _)
      rw [← hu, ih (by omega) u, hpull i (by omega)]
  have hG : ∀ v : G, v = zeroG := by
    intro v
    exact hj _ _ ((hH n le_rfl _).trans (hH n le_rfl _).symm)
  refine ⟨hG, fun t => restrict (Classical.choose (hsurj t)), ?_, ?_, ?_⟩
  · intro a
    exact (hres _ _).mpr (Classical.choose_spec (hsurj (modπ a)))
  · intro s t hst
    have := (hres _ _).mp hst
    rwa [Classical.choose_spec (hsurj s), Classical.choose_spec (hsurj t)] at this
  · intro v
    obtain ⟨a, ha⟩ := (hdelta v).mp (hG _)
    refine ⟨modπ a, ?_⟩
    rw [← ha]
    exact (hres _ _).mpr (Classical.choose_spec (hsurj (modπ a)))
