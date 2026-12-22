import OMAStatements.S_mo_81575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81575.main := by
  intro f F γ v P _ hF hFc _ hγc hγ0 hγ1 hγb hγd hint
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1 ∪ {P}) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; right; simp [hγ0]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'; right; simp [hγ1]
    left; exact hγb t ⟨h, h'⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hFc.comp hγc hmaps)
    (fun t ht => (hF _ (hγb t ht)).comp t (hγd t ht)) hint]
  simp [hγ0, hγ1]
